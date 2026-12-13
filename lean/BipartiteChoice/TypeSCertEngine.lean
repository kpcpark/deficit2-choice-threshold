import BipartiteChoice.TypeSCert

/-!
# BipartiteChoice — Module 4a-0: Fast Single-Pass `BPoly` & Base-7 WL `S_5`-Orbit Engine (`BipartiteChoice/TypeSCertEngine.lean`)

Zero-`sorry`, zero-`native_decide` kernel engine accelerating the 46-`g`-group / 112-square
Type `S` L1-slack certificate:
1. Single-pass `split5B`/`split6B`/`mulMonB` bucketed multiplication (`O(N)` with zero nested
   call-by-name re-evaluation) using primitive `Nat`/`Int` operations.
2. Strict base-7 1-step Weisfeiler–Leman `S_5`-orbit canonicalizer `canonWL` (`2.19` avg
   perms/monomial) + 4-slice bucket additivity `avgOrbitBPoly_split4`.
3. Compact `S_5`-orbit form `certS_fCompactB` (`1,755` raw terms → `106`-term `certS_fOrb`).
-/

namespace BipartiteChoice

/-! ### 1. Fast Primitive `SPoly`/`BPoly` Arithmetic & Single-Pass Multipliers -/

section FastBPolyEngine

def fNat {α : Type} : ℕ → (ℕ → α) → α
  | 0, f => f 0
  | k + 1, f => f (k + 1)

lemma fNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : fNat n f = f n := by
  cases n <;> rfl

def mergeAddGoF (m₁ : ℕ) (c₁ : ℤ) (p' : SPoly) (recP : SPoly → SPoly) : SPoly → SPoly
  | [] => (m₁, c₁) :: p'
  | (m₂, c₂) :: q' =>
    match Nat.blt m₁ m₂ with
    | true => (m₁, c₁) :: recP ((m₂, c₂) :: q')
    | false =>
      match Nat.blt m₂ m₁ with
      | true => (m₂, c₂) :: mergeAddGoF m₁ c₁ p' recP q'
      | false =>
        let s := Int.add c₁ c₂
        match s == 0 with
        | true => recP q'
        | false => (m₁, s) :: recP q'

def mergeAddF : SPoly → SPoly → SPoly
  | [], q => q
  | (m₁, c₁) :: p', q => mergeAddGoF m₁ c₁ p' (mergeAddF p') q

private lemma evalPoly_mergeAddGoF (v : ℕ → ℝ) (m₁ : ℕ) (c₁ : ℤ) (p' : SPoly)
    (recP : SPoly → SPoly) (hrec : ∀ q, evalPoly v (recP q) = evalPoly v p' + evalPoly v q) :
    ∀ q : SPoly, evalPoly v (mergeAddGoF m₁ c₁ p' recP q) =
      (c₁ : ℝ) * evalMonom v m₁ + evalPoly v p' + evalPoly v q := by
  intro q; induction q with
  | nil => simp [mergeAddGoF, evalPoly]
  | cons t q' ih =>
    rcases t with ⟨m₂, c₂⟩; unfold mergeAddGoF
    cases h1 : Nat.blt m₁ m₂
    · cases h2 : Nat.blt m₂ m₁
      · have hm : m₁ = m₂ := by
          have h1' : ¬ m₁ < m₂ := fun h => by rw [← Nat.blt_eq] at h; rw [h] at h1; cases h1
          have h2' : ¬ m₂ < m₁ := fun h => by rw [← Nat.blt_eq] at h; rw [h] at h2; cases h2
          omega
        cases h3 : (Int.add c₁ c₂ == 0)
        · simp only [h3, evalPoly, hrec, hm]
          change ((c₁ + c₂ : ℤ) : ℝ) * _ + _ = _; push_cast; ring
        · have hs : c₁ + c₂ = 0 := by simpa [Int.add_def] using h3
          have hsR : (c₁ : ℝ) + (c₂ : ℝ) = 0 := by exact_mod_cast hs
          simp only [h3, evalPoly, hrec, hm]
          calc evalPoly v p' + evalPoly v q'
              = ((c₁ : ℝ) + (c₂ : ℝ)) * evalMonom v m₂ + (evalPoly v p' + evalPoly v q') := by rw [hsR]; ring
            _ = _ := by ring
      · simp only [evalPoly, ih]; ring
    · simp only [evalPoly, hrec]; ring

lemma evalPoly_mergeAddF (v : ℕ → ℝ) (p q : SPoly) :
    evalPoly v (mergeAddF p q) = evalPoly v p + evalPoly v q := by
  induction p generalizing q with
  | nil => simp [mergeAddF, evalPoly]
  | cons t p' ih =>
    rcases t with ⟨m₁, c₁⟩; simp only [mergeAddF, evalPoly]
    rw [evalPoly_mergeAddGoF v m₁ c₁ p' (mergeAddF p') ih q]

lemma avgOrbitPoly_mergeAddF (p q : SPoly) (v : ℕ → ℝ) :
    avgOrbitPoly (mergeAddF p q) v = avgOrbitPoly p v + avgOrbitPoly q v := by
  unfold avgOrbitPoly; simp only [evalPoly_mergeAddF, Finset.sum_add_distrib]; ring

private lemma boundedPoly_mergeAddGoF {d : ℕ} {m₁ : ℕ} {c₁ : ℤ} {p' : SPoly}
    {recP : SPoly → SPoly} (hm₁ : m₁ < 8 ^ 16 ∧ sumDigits m₁ ≤ d) (hp' : BoundedPoly d p')
    (hrec : ∀ q, BoundedPoly d q → BoundedPoly d (recP q)) :
    ∀ q : SPoly, BoundedPoly d q → BoundedPoly d (mergeAddGoF m₁ c₁ p' recP q) := by
  intro q hq; induction q with
  | nil =>
    intro t ht; simp only [mergeAddGoF, List.mem_cons] at ht
    rcases ht with rfl | ht; exact hm₁; exact hp' t ht
  | cons u q' ih =>
    rcases u with ⟨m₂, c₂⟩
    have hm₂ := hq (m₂, c₂) (List.mem_cons_self ..)
    have hq' : BoundedPoly d q' := fun x hx => hq x (List.mem_cons_of_mem _ hx)
    intro t ht; unfold mergeAddGoF at ht
    cases h1 : Nat.blt m₁ m₂ <;> simp only [h1] at ht
    · cases h2 : Nat.blt m₂ m₁ <;> simp only [h2] at ht
      · cases h3 : (Int.add c₁ c₂ == 0) <;> simp only [h3] at ht
        · rcases List.mem_cons.mp ht with rfl | ht; exact hm₁; exact hrec q' hq' t ht
        · exact hrec q' hq' t ht
      · rcases List.mem_cons.mp ht with rfl | ht; exact hm₂; exact ih hq' t ht
    · rcases List.mem_cons.mp ht with rfl | ht; exact hm₁; exact hrec _ hq t ht

lemma boundedPoly_mergeAddF {d : ℕ} {p q : SPoly} (hp : BoundedPoly d p) (hq : BoundedPoly d q) :
    BoundedPoly d (mergeAddF p q) := by
  induction p generalizing q with
  | nil => simpa [mergeAddF] using hq
  | cons t p' ih =>
    rcases t with ⟨m₁, c₁⟩
    exact boundedPoly_mergeAddGoF (hp (m₁, c₁) (List.mem_cons_self ..))
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun r hr => ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hr) q hq

def addBPolyF : BPoly → BPoly → BPoly
  | [], _ => []
  | _, [] => []
  | a :: ar, b :: br => mergeAddF a b :: addBPolyF ar br

lemma evalBPoly_addBPolyF (v : ℕ → ℝ) :
    ∀ {a b : BPoly}, a.length = b.length →
      evalBPoly v (addBPolyF a b) = evalBPoly v a + evalBPoly v b := by
  intro a; induction a with
  | nil => intro b h; cases b <;> simp_all [addBPolyF, evalBPoly]
  | cons p ar ih =>
    intro b h; cases b with
    | nil => simp at h
    | cons q br =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have hrec := ih h
      simp only [addBPolyF, evalBPoly, List.map_cons, List.sum_cons, evalPoly_mergeAddF] at hrec ⊢
      linarith

lemma boundedBPoly_addBPolyF {d : ℕ} {a b : BPoly} (ha : BoundedBPoly d a) (hb : BoundedBPoly d b) :
    BoundedBPoly d (addBPolyF a b) := by
  have go : ∀ (xs ys : BPoly), xs.length = ys.length →
      (∀ p ∈ xs, BoundedPoly d p) → (∀ q ∈ ys, BoundedPoly d q) →
      (addBPolyF xs ys).length = xs.length ∧ ∀ r ∈ addBPolyF xs ys, BoundedPoly d r := by
    intro xs; induction xs with
    | nil => intro ys h _ _; cases ys <;> simp_all [addBPolyF]
    | cons x xr ih =>
      intro ys h hxs hys; cases ys with
      | nil => simp at h
      | cons y yr =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        obtain ⟨hl, hb'⟩ := ih yr h (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
          (fun u hu => hys u (List.mem_cons_of_mem _ hu))
        refine ⟨by simp [addBPolyF, hl], fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact boundedPoly_mergeAddF (hxs x (List.mem_cons_self ..)) (hys y (List.mem_cons_self ..))
        · exact hb' r hr
  obtain ⟨hl, hb'⟩ := go a b (ha.1.trans hb.1.symm) ha.2 hb.2
  exact ⟨hl.trans ha.1, hb'⟩

def addLB (bs : List BPoly) : BPoly := bs.foldl addBPolyF emptyBPoly

def splitAtB : ℕ → BPoly → BPoly × BPoly
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | k + 1, x :: xs => match splitAtB k xs with | (l, r) => (x :: l, r)

private lemma splitAtB_append : ∀ (k : ℕ) (xs : BPoly),
    (splitAtB k xs).1 ++ (splitAtB k xs).2 = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => by
    unfold splitAtB; dsimp only
    have ih := splitAtB_append k xs
    cases h : splitAtB k xs with
    | mk l r => rw [h] at ih; simp [ih]

def rotR61F (m₀ : ℕ) (bs : BPoly) : BPoly :=
  fNat (Nat.mod (Nat.sub 61 (Nat.mod m₀ 61)) 61) fun k =>
    match splitAtB k bs with | (l, r) => r ++ l

lemma evalBPoly_rotR61F (v : ℕ → ℝ) (m₀ : ℕ) (bs : BPoly) :
    evalBPoly v (rotR61F m₀ bs) = evalBPoly v bs := by
  unfold rotR61F; rw [fNat_eq]
  set k := Nat.mod (Nat.sub 61 (Nat.mod m₀ 61)) 61
  have happ := splitAtB_append k bs
  cases h : splitAtB k bs with
  | mk l r =>
    rw [h] at happ; dsimp only at happ ⊢
    unfold evalBPoly
    rw [List.map_append, List.sum_append, add_comm, ← List.sum_append, ← List.map_append, happ]

lemma boundedBPoly_rotR61F {d : ℕ} (m₀ : ℕ) {bs : BPoly} (hbs : BoundedBPoly d bs) :
    BoundedBPoly d (rotR61F m₀ bs) := by
  unfold rotR61F; rw [fNat_eq]
  set k := Nat.mod (Nat.sub 61 (Nat.mod m₀ 61)) 61
  have happ := splitAtB_append k bs
  cases h : splitAtB k bs with
  | mk l r =>
    rw [h] at happ; dsimp only at happ ⊢
    refine ⟨?_, fun p hp => ?_⟩
    · have hl : (l ++ r).length = bs.length := congrArg List.length happ
      rw [List.length_append, add_comm, ← List.length_append, hl, hbs.1]
    · apply hbs.2 p; rw [← happ, List.mem_append]
      rcases List.mem_append.mp hp with hr | hl; exact Or.inr hr; exact Or.inl hl

def mulMonB (m₀ : ℕ) (c₀ : ℤ) (bs : BPoly) : BPoly :=
  (rotR61F m₀ bs).map (fun p => p.map (fun t => (Nat.add m₀ t.1, Int.mul c₀ t.2)))

private lemma evalPoly_shift (v : ℕ → ℝ) {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {m₀ : ℕ} (hm₀ : m₀ < 8 ^ 16 ∧ sumDigits m₀ ≤ d₁) (c₀ : ℤ) {p : SPoly} (hp : BoundedPoly d₂ p) :
    evalPoly v (p.map (fun t => (Nat.add m₀ t.1, Int.mul c₀ t.2))) =
      (c₀ : ℝ) * evalMonom v m₀ * evalPoly v p := by
  induction p with
  | nil => simp [evalPoly]
  | cons t rest ih =>
    have ht := hp t (List.mem_cons_self ..)
    have hrest : BoundedPoly d₂ rest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, evalPoly, ih hrest]
    change ((c₀ * t.2 : ℤ) : ℝ) * evalMonom v (m₀ + t.1) + _ = _
    rw [evalMonom_add v hm₀.1 ht.1 (by omega)]; push_cast; ring

private lemma boundedPoly_shift {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {m₀ : ℕ} (hm₀ : m₀ < 8 ^ 16 ∧ sumDigits m₀ ≤ d₁) (c₀ : ℤ) {p : SPoly} (hp : BoundedPoly d₂ p) :
    BoundedPoly (d₁ + d₂) (p.map (fun t => (Nat.add m₀ t.1, Int.mul c₀ t.2))) := by
  intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  have hs' := hp s hs
  obtain ⟨hlt, hsd⟩ := sumDigitsAux_add 16 m₀ s.1 hm₀.1 hs'.1 (by unfold sumDigits at *; omega)
  exact ⟨hlt, by unfold sumDigits at *; dsimp only; exact hsd ▸ (by omega)⟩

lemma boundedBPoly_mulMonB {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {m₀ : ℕ} (hm₀ : m₀ < 8 ^ 16 ∧ sumDigits m₀ ≤ d₁) (c₀ : ℤ) {bs : BPoly} (hbs : BoundedBPoly d₂ bs) :
    BoundedBPoly (d₁ + d₂) (mulMonB m₀ c₀ bs) := by
  have hrot := boundedBPoly_rotR61F m₀ hbs
  exact ⟨by simp [mulMonB, hrot.1], fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact boundedPoly_shift hd hm₀ c₀ (hrot.2 q hq)⟩

lemma evalBPoly_mulMonB (v : ℕ → ℝ) {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {m₀ : ℕ} (hm₀ : m₀ < 8 ^ 16 ∧ sumDigits m₀ ≤ d₁) (c₀ : ℤ) {bs : BPoly} (hbs : BoundedBPoly d₂ bs) :
    evalBPoly v (mulMonB m₀ c₀ bs) = (c₀ : ℝ) * evalMonom v m₀ * evalBPoly v bs := by
  unfold mulMonB
  have hrot := boundedBPoly_rotR61F m₀ hbs
  have go : ∀ (xs : BPoly), (∀ p ∈ xs, BoundedPoly d₂ p) →
      evalBPoly v (xs.map (fun p => p.map (fun t => (Nat.add m₀ t.1, Int.mul c₀ t.2)))) =
        (c₀ : ℝ) * evalMonom v m₀ * evalBPoly v xs := by
    intro xs; induction xs with
    | nil => intro _; simp [evalBPoly]
    | cons p rest ih =>
      intro hxs; simp only [List.map_cons, evalBPoly, List.sum_cons] at ih ⊢
      rw [evalPoly_shift v hd hm₀ c₀ (hxs p (List.mem_cons_self ..)),
          ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))]; ring
  rw [go _ hrot.2, evalBPoly_rotR61F]

/-- Single-pass 5-term multiplier on `SPoly`/`BPoly` (evaluates `bs` exactly once). -/
def split5SP (m₀ m₁ m₂ m₃ m₄ : ℕ) (c₀ c₁ c₂ c₃ c₄ : ℤ) :
    SPoly → SPoly × SPoly × SPoly × SPoly × SPoly
  | [] => ([], [], [], [], [])
  | (m, c) :: rest =>
    match split5SP m₀ m₁ m₂ m₃ m₄ c₀ c₁ c₂ c₃ c₄ rest with
    | (a0, a1, a2, a3, a4) =>
      ((Nat.add m₀ m, Int.mul c₀ c) :: a0, (Nat.add m₁ m, Int.mul c₁ c) :: a1,
       (Nat.add m₂ m, Int.mul c₂ c) :: a2, (Nat.add m₃ m, Int.mul c₃ c) :: a3,
       (Nat.add m₄ m, Int.mul c₄ c) :: a4)

def split5B (m₀ m₁ m₂ m₃ m₄ : ℕ) (c₀ c₁ c₂ c₃ c₄ : ℤ) :
    BPoly → BPoly × BPoly × BPoly × BPoly × BPoly
  | [] => ([], [], [], [], [])
  | p :: rest =>
    match split5SP m₀ m₁ m₂ m₃ m₄ c₀ c₁ c₂ c₃ c₄ p, split5B m₀ m₁ m₂ m₃ m₄ c₀ c₁ c₂ c₃ c₄ rest with
    | (a0, a1, a2, a3, a4), (b0, b1, b2, b3, b4) => (a0 :: b0, a1 :: b1, a2 :: b2, a3 :: b3, a4 :: b4)

def mul5B (m₀ m₁ m₂ m₃ m₄ : ℕ) (c₀ c₁ c₂ c₃ c₄ : ℤ) (bs : BPoly) : BPoly :=
  match split5B m₀ m₁ m₂ m₃ m₄ c₀ c₁ c₂ c₃ c₄ bs with
  | (b0, b1, b2, b3, b4) =>
    addBPolyF (addBPolyF (rotR61F m₀ b0) (rotR61F m₁ b1))
      (addBPolyF (rotR61F m₂ b2) (addBPolyF (rotR61F m₃ b3) (rotR61F m₄ b4)))

private lemma split5SP_eq (m₀ m₁ m₂ m₃ m₄ : ℕ) (c₀ c₁ c₂ c₃ c₄ : ℤ) (p : SPoly) :
    split5SP m₀ m₁ m₂ m₃ m₄ c₀ c₁ c₂ c₃ c₄ p =
      (p.map (fun t => (Nat.add m₀ t.1, Int.mul c₀ t.2)),
       p.map (fun t => (Nat.add m₁ t.1, Int.mul c₁ t.2)),
       p.map (fun t => (Nat.add m₂ t.1, Int.mul c₂ t.2)),
       p.map (fun t => (Nat.add m₃ t.1, Int.mul c₃ t.2)),
       p.map (fun t => (Nat.add m₄ t.1, Int.mul c₄ t.2))) := by
  induction p with
  | nil => rfl
  | cons t r ih => rcases t with ⟨m, c⟩; simp [split5SP, ih]

private lemma split5B_eq (m₀ m₁ m₂ m₃ m₄ : ℕ) (c₀ c₁ c₂ c₃ c₄ : ℤ) (bs : BPoly) :
    split5B m₀ m₁ m₂ m₃ m₄ c₀ c₁ c₂ c₃ c₄ bs =
      (bs.map (fun p => p.map (fun t => (Nat.add m₀ t.1, Int.mul c₀ t.2))),
       bs.map (fun p => p.map (fun t => (Nat.add m₁ t.1, Int.mul c₁ t.2))),
       bs.map (fun p => p.map (fun t => (Nat.add m₂ t.1, Int.mul c₂ t.2))),
       bs.map (fun p => p.map (fun t => (Nat.add m₃ t.1, Int.mul c₃ t.2))),
       bs.map (fun p => p.map (fun t => (Nat.add m₄ t.1, Int.mul c₄ t.2)))) := by
  induction bs with
  | nil => rfl
  | cons p r ih => simp [split5B, split5SP_eq, ih]

private lemma map_rotR61F_comm (f : SPoly → SPoly) (m₀ : ℕ) (bs : BPoly) :
    rotR61F m₀ (bs.map f) = (rotR61F m₀ bs).map f := by
  have hsp : ∀ (k : ℕ) (xs : BPoly), splitAtB k (xs.map f) = ((splitAtB k xs).1.map f, (splitAtB k xs).2.map f) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro xs; cases xs with
      | nil => rfl
      | cons x r => simp only [List.map_cons, splitAtB, ih]
  unfold rotR61F; rw [fNat_eq, fNat_eq, hsp]; simp [List.map_append]

lemma mul5B_spec (v : ℕ → ℝ) {d : ℕ} (hd : 1 + d < 8)
    (m₀ m₁ m₂ m₃ m₄ : ℕ) (hm0 : m₀ < 8 ^ 16 ∧ sumDigits m₀ ≤ 1)
    (hm1 : m₁ < 8 ^ 16 ∧ sumDigits m₁ ≤ 1) (hm2 : m₂ < 8 ^ 16 ∧ sumDigits m₂ ≤ 1)
    (hm3 : m₃ < 8 ^ 16 ∧ sumDigits m₃ ≤ 1) (hm4 : m₄ < 8 ^ 16 ∧ sumDigits m₄ ≤ 1)
    (c₀ c₁ c₂ c₃ c₄ : ℤ) {bs : BPoly} (hbs : BoundedBPoly d bs) :
    BoundedBPoly (1 + d) (mul5B m₀ m₁ m₂ m₃ m₄ c₀ c₁ c₂ c₃ c₄ bs) ∧
    evalBPoly v (mul5B m₀ m₁ m₂ m₃ m₄ c₀ c₁ c₂ c₃ c₄ bs) =
      evalPoly v [(m₀, c₀), (m₁, c₁), (m₂, c₂), (m₃, c₃), (m₄, c₄)] * evalBPoly v bs := by
  unfold mul5B; rw [split5B_eq]; dsimp only
  simp only [map_rotR61F_comm]
  change BoundedBPoly (1 + d) (addBPolyF (addBPolyF (mulMonB m₀ c₀ bs) (mulMonB m₁ c₁ bs))
      (addBPolyF (mulMonB m₂ c₂ bs) (addBPolyF (mulMonB m₃ c₃ bs) (mulMonB m₄ c₄ bs)))) ∧
    evalBPoly v (addBPolyF (addBPolyF (mulMonB m₀ c₀ bs) (mulMonB m₁ c₁ bs))
      (addBPolyF (mulMonB m₂ c₂ bs) (addBPolyF (mulMonB m₃ c₃ bs) (mulMonB m₄ c₄ bs)))) = _
  have hb0 := boundedBPoly_mulMonB hd hm0 c₀ hbs
  have hb1 := boundedBPoly_mulMonB hd hm1 c₁ hbs
  have hb2 := boundedBPoly_mulMonB hd hm2 c₂ hbs
  have hb3 := boundedBPoly_mulMonB hd hm3 c₃ hbs
  have hb4 := boundedBPoly_mulMonB hd hm4 c₄ hbs
  have hb34 := boundedBPoly_addBPolyF hb3 hb4
  have hb234 := boundedBPoly_addBPolyF hb2 hb34
  have hb01 := boundedBPoly_addBPolyF hb0 hb1
  refine ⟨boundedBPoly_addBPolyF hb01 hb234, ?_⟩
  rw [evalBPoly_addBPolyF v (hb01.1.trans hb234.1.symm),
      evalBPoly_addBPolyF v (hb0.1.trans hb1.1.symm),
      evalBPoly_addBPolyF v (hb2.1.trans hb34.1.symm),
      evalBPoly_addBPolyF v (hb3.1.trans hb4.1.symm),
      evalBPoly_mulMonB v hd hm0 c₀ hbs, evalBPoly_mulMonB v hd hm1 c₁ hbs,
      evalBPoly_mulMonB v hd hm2 c₂ hbs, evalBPoly_mulMonB v hd hm3 c₃ hbs,
      evalBPoly_mulMonB v hd hm4 c₄ hbs]
  simp only [evalPoly]; ring

/-- Single-pass 6-term `s_i` multiplier `1 - m_i - ∑ x_{ij}` on `BPoly`. -/
def split6SP (m₁ m₂ m₃ m₄ m₅ : ℕ) :
    SPoly → SPoly × SPoly × SPoly × SPoly × SPoly × SPoly
  | [] => ([], [], [], [], [], [])
  | (m, c) :: rest =>
    match split6SP m₁ m₂ m₃ m₄ m₅ rest with
    | (a0, a1, a2, a3, a4, a5) =>
      let nc := Int.neg c
      ((m, c) :: a0, (Nat.add m₁ m, nc) :: a1, (Nat.add m₂ m, nc) :: a2,
       (Nat.add m₃ m, nc) :: a3, (Nat.add m₄ m, nc) :: a4, (Nat.add m₅ m, nc) :: a5)

def split6B (m₁ m₂ m₃ m₄ m₅ : ℕ) :
    BPoly → BPoly × BPoly × BPoly × BPoly × BPoly × BPoly
  | [] => ([], [], [], [], [], [])
  | p :: rest =>
    match split6SP m₁ m₂ m₃ m₄ m₅ p, split6B m₁ m₂ m₃ m₄ m₅ rest with
    | (a0, a1, a2, a3, a4, a5), (b0, b1, b2, b3, b4, b5) =>
      (a0 :: b0, a1 :: b1, a2 :: b2, a3 :: b3, a4 :: b4, a5 :: b5)

def mulSiB (m₁ m₂ m₃ m₄ m₅ : ℕ) (bs : BPoly) : BPoly :=
  match split6B m₁ m₂ m₃ m₄ m₅ bs with
  | (b0, b1, b2, b3, b4, b5) =>
    addBPolyF (addBPolyF b0 (rotR61F m₁ b1))
      (addBPolyF (addBPolyF (rotR61F m₂ b2) (rotR61F m₃ b3))
        (addBPolyF (rotR61F m₄ b4) (rotR61F m₅ b5)))

private lemma split6SP_eq (m₁ m₂ m₃ m₄ m₅ : ℕ) (p : SPoly) :
    split6SP m₁ m₂ m₃ m₄ m₅ p =
      (p,
       p.map (fun t => (Nat.add m₁ t.1, Int.mul (-1) t.2)),
       p.map (fun t => (Nat.add m₂ t.1, Int.mul (-1) t.2)),
       p.map (fun t => (Nat.add m₃ t.1, Int.mul (-1) t.2)),
       p.map (fun t => (Nat.add m₄ t.1, Int.mul (-1) t.2)),
       p.map (fun t => (Nat.add m₅ t.1, Int.mul (-1) t.2))) := by
  induction p with
  | nil => rfl
  | cons t r ih =>
    rcases t with ⟨m, c⟩
    have hneg : Int.neg c = Int.mul (-1) c := by change -c = (-1) * c; ring
    simp [split6SP, ih, hneg]

private lemma split6B_eq (m₁ m₂ m₃ m₄ m₅ : ℕ) (bs : BPoly) :
    split6B m₁ m₂ m₃ m₄ m₅ bs =
      (bs,
       bs.map (fun p => p.map (fun t => (Nat.add m₁ t.1, Int.mul (-1) t.2))),
       bs.map (fun p => p.map (fun t => (Nat.add m₂ t.1, Int.mul (-1) t.2))),
       bs.map (fun p => p.map (fun t => (Nat.add m₃ t.1, Int.mul (-1) t.2))),
       bs.map (fun p => p.map (fun t => (Nat.add m₄ t.1, Int.mul (-1) t.2))),
       bs.map (fun p => p.map (fun t => (Nat.add m₅ t.1, Int.mul (-1) t.2)))) := by
  induction bs with
  | nil => rfl
  | cons p r ih => simp [split6B, split6SP_eq, ih]

lemma mulSiB_spec (v : ℕ → ℝ) {d : ℕ} (hd : 1 + d < 8)
    (m₁ m₂ m₃ m₄ m₅ : ℕ) (hm1 : m₁ < 8 ^ 16 ∧ sumDigits m₁ ≤ 1)
    (hm2 : m₂ < 8 ^ 16 ∧ sumDigits m₂ ≤ 1) (hm3 : m₃ < 8 ^ 16 ∧ sumDigits m₃ ≤ 1)
    (hm4 : m₄ < 8 ^ 16 ∧ sumDigits m₄ ≤ 1) (hm5 : m₅ < 8 ^ 16 ∧ sumDigits m₅ ≤ 1)
    {bs : BPoly} (hbs : BoundedBPoly d bs) :
    BoundedBPoly (1 + d) (mulSiB m₁ m₂ m₃ m₄ m₅ bs) ∧
    evalBPoly v (mulSiB m₁ m₂ m₃ m₄ m₅ bs) =
      evalPoly v [(0, 1), (m₁, -1), (m₂, -1), (m₃, -1), (m₄, -1), (m₅, -1)] * evalBPoly v bs := by
  unfold mulSiB; rw [split6B_eq]; dsimp only
  simp only [map_rotR61F_comm]
  change BoundedBPoly (1 + d) (addBPolyF (addBPolyF bs (mulMonB m₁ (-1) bs))
      (addBPolyF (addBPolyF (mulMonB m₂ (-1) bs) (mulMonB m₃ (-1) bs))
        (addBPolyF (mulMonB m₄ (-1) bs) (mulMonB m₅ (-1) bs)))) ∧
    evalBPoly v (addBPolyF (addBPolyF bs (mulMonB m₁ (-1) bs))
      (addBPolyF (addBPolyF (mulMonB m₂ (-1) bs) (mulMonB m₃ (-1) bs))
        (addBPolyF (mulMonB m₄ (-1) bs) (mulMonB m₅ (-1) bs)))) = _
  have hb0 : BoundedBPoly (1 + d) bs :=
    ⟨hbs.1, fun p hp t ht => ⟨(hbs.2 p hp t ht).1, le_trans (hbs.2 p hp t ht).2 (by omega)⟩⟩
  have hb1 := boundedBPoly_mulMonB hd hm1 (-1) hbs
  have hb2 := boundedBPoly_mulMonB hd hm2 (-1) hbs
  have hb3 := boundedBPoly_mulMonB hd hm3 (-1) hbs
  have hb4 := boundedBPoly_mulMonB hd hm4 (-1) hbs
  have hb5 := boundedBPoly_mulMonB hd hm5 (-1) hbs
  have hb01 := boundedBPoly_addBPolyF hb0 hb1
  have hb23 := boundedBPoly_addBPolyF hb2 hb3
  have hb45 := boundedBPoly_addBPolyF hb4 hb5
  have hb25 := boundedBPoly_addBPolyF hb23 hb45
  refine ⟨boundedBPoly_addBPolyF hb01 hb25, ?_⟩
  rw [evalBPoly_addBPolyF v (hb01.1.trans hb25.1.symm),
      evalBPoly_addBPolyF v (hb0.1.trans hb1.1.symm),
      evalBPoly_addBPolyF v (hb23.1.trans hb45.1.symm),
      evalBPoly_addBPolyF v (hb2.1.trans hb3.1.symm),
      evalBPoly_addBPolyF v (hb4.1.trans hb5.1.symm),
      evalBPoly_mulMonB v hd hm1 (-1) hbs, evalBPoly_mulMonB v hd hm2 (-1) hbs,
      evalBPoly_mulMonB v hd hm3 (-1) hbs, evalBPoly_mulMonB v hd hm4 (-1) hbs,
      evalBPoly_mulMonB v hd hm5 (-1) hbs]
  simp only [evalPoly, evalMonom_zero]; push_cast; ring

def mulS0B := mulSiB 1 32768 262144 2097152 16777216
def mulS1B := mulSiB 8 32768 134217728 1073741824 8589934592
def mulS2B := mulSiB 64 262144 134217728 68719476736 549755813888
def mulS3B := mulSiB 512 2097152 1073741824 68719476736 4398046511104
def mulS4B := mulSiB 4096 16777216 8589934592 549755813888 4398046511104
def mulQ0B := mul5B 1 8 64 512 4096 (-2) 1 1 1 1
def mulQ1B := mul5B 1 8 64 512 4096 1 (-2) 1 1 1
def mulQ2B := mul5B 1 8 64 512 4096 1 1 (-2) 1 1
def mulQ3B := mul5B 1 8 64 512 4096 1 1 1 (-2) 1
def mulQ4B := mul5B 1 8 64 512 4096 1 1 1 1 (-2)

def sqPolyF : SPoly → SPoly
  | [] => []
  | (m, c) :: rest =>
    mergeAddF ((Nat.add m m, Int.mul c c) ::
      rest.map (fun t => (Nat.add m t.1, Int.mul (Int.mul 2 c) t.2))) (sqPolyF rest)

def sumSqF : List (ℤ × SPoly) → SPoly
  | [] => []
  | (w, L) :: rest => mergeAddF ((sqPolyF L).map (fun t => (t.1, Int.mul w t.2))) (sumSqF rest)

def insB (b m : ℕ) (c : ℤ) : BPoly → BPoly
  | [] => []
  | p :: r => match b with | 0 => mergeAddF p [(m, c)] :: r | b' + 1 => p :: insB b' m c r

def ofSPolyF (p : SPoly) : BPoly :=
  p.foldl (fun acc t => insB (Nat.mod t.1 61) t.1 t.2 acc) emptyBPoly

def qBF (sqs : List (ℤ × SPoly)) : BPoly := ofSPolyF (sumSqF sqs)

private lemma boundedPoly_sqPolyF {d : ℕ} (hd : d + d < 8) :
    ∀ {p : SPoly}, BoundedPoly d p → BoundedPoly (d + d) (sqPolyF p)
  | [], _ => fun _ h => (List.not_mem_nil h).elim
  | (m, c) :: rest, hp => by
    have hm := hp (m, c) (List.mem_cons_self ..); dsimp only at hm
    have hrest : BoundedPoly d rest := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    have hhead : BoundedPoly (d + d) ((Nat.add m m, Int.mul c c) ::
        rest.map (fun t => (Nat.add m t.1, Int.mul (Int.mul 2 c) t.2))) := by
      intro x hx; simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨t, ht, rfl⟩
      · obtain ⟨hlt, hsd⟩ := sumDigitsAux_add 16 m m hm.1 hm.1 (by unfold sumDigits at hm; omega)
        exact ⟨hlt, by unfold sumDigits at *; dsimp only; exact hsd ▸ (by omega)⟩
      · have ht' := hrest t ht
        obtain ⟨hlt, hsd⟩ := sumDigitsAux_add 16 m t.1 hm.1 ht'.1 (by unfold sumDigits at hm ht'; omega)
        exact ⟨hlt, by unfold sumDigits at *; dsimp only; exact hsd ▸ (by omega)⟩
    exact boundedPoly_mergeAddF hhead (boundedPoly_sqPolyF hd hrest)

private lemma evalPoly_sqPolyF (v : ℕ → ℝ) {d : ℕ} (hd : d + d < 8) :
    ∀ {p : SPoly}, BoundedPoly d p → evalPoly v (sqPolyF p) = (evalPoly v p) ^ 2
  | [], _ => by simp [sqPolyF, evalPoly]
  | (m, c) :: rest, hp => by
    have hm := hp (m, c) (List.mem_cons_self ..)
    have hrest : BoundedPoly d rest := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    have hcross := evalPoly_shift v hd hm (Int.mul 2 c) hrest
    simp only [sqPolyF, evalPoly_mergeAddF, evalPoly]
    change ((c * c : ℤ) : ℝ) * evalMonom v (m + m) + _ + _ = _
    rw [evalMonom_add v hm.1 hm.1 (by omega), hcross, evalPoly_sqPolyF v hd hrest]
    simp only [Int.mul_def]; push_cast; ring

private lemma insB_len (b m : ℕ) (c : ℤ) (bs : BPoly) : (insB b m c bs).length = bs.length := by
  induction bs generalizing b with
  | nil => simp [insB]
  | cons p r ih => cases b <;> simp [insB, ih]

private lemma evalBPoly_insB (v : ℕ → ℝ) (b m : ℕ) (c : ℤ) (bs : BPoly) (hb : b < bs.length) :
    evalBPoly v (insB b m c bs) = evalBPoly v bs + (c : ℝ) * evalMonom v m := by
  induction bs generalizing b with
  | nil => simp at hb
  | cons p r ih =>
    cases b with
    | zero => simp only [insB, evalBPoly, List.map_cons, List.sum_cons, evalPoly_mergeAddF, evalPoly]; ring
    | succ b' =>
      simp only [List.length_cons] at hb
      simp only [insB, evalBPoly, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih b' (by omega)]; ring

private lemma boundedBPoly_insB {d : ℕ} (b : ℕ) {m : ℕ} (hm : m < 8 ^ 16 ∧ sumDigits m ≤ d)
    (c : ℤ) {bs : BPoly} (hbs : BoundedBPoly d bs) : BoundedBPoly d (insB b m c bs) := by
  refine ⟨by rw [insB_len, hbs.1], ?_⟩
  have go : ∀ (xs : BPoly) (k : ℕ), (∀ p ∈ xs, BoundedPoly d p) →
      ∀ q ∈ insB k m c xs, BoundedPoly d q := by
    intro xs; induction xs with
    | nil => intro _ _ q hq; simp [insB] at hq
    | cons p r ih =>
      intro k hxs q hq; cases k with
      | zero =>
        rcases List.mem_cons.mp hq with rfl | hq
        · exact boundedPoly_mergeAddF (hxs p (List.mem_cons_self ..)) (fun t ht => by
            have := List.mem_singleton.mp ht; subst this; exact hm)
        · exact hxs q (List.mem_cons_of_mem _ hq)
      | succ k' =>
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hxs _ (List.mem_cons_self ..)
        · exact ih k' (fun u hu => hxs u (List.mem_cons_of_mem _ hu)) q hq
  exact go bs b hbs.2

lemma boundedBPoly_ofSPolyF {d : ℕ} {p : SPoly} (hp : BoundedPoly d p) : BoundedBPoly d (ofSPolyF p) := by
  have go : ∀ (xs : SPoly) (acc : BPoly), BoundedPoly d xs → BoundedBPoly d acc →
      BoundedBPoly d (xs.foldl (fun a t => insB (Nat.mod t.1 61) t.1 t.2 a) acc) := by
    intro xs; induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons t r ih =>
      intro acc hxs hacc
      exact ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        (boundedBPoly_insB _ (hxs t (List.mem_cons_self ..)) t.2 hacc)
  exact go p emptyBPoly hp (boundedBPoly_empty _)

lemma evalBPoly_ofSPolyF (v : ℕ → ℝ) (p : SPoly) : evalBPoly v (ofSPolyF p) = evalPoly v p := by
  have go : ∀ (xs : SPoly) (acc : BPoly), acc.length = 61 →
      evalBPoly v (xs.foldl (fun a t => insB (Nat.mod t.1 61) t.1 t.2 a) acc) =
        evalBPoly v acc + evalPoly v xs := by
    intro xs; induction xs with
    | nil => intro acc _; simp [evalPoly]
    | cons t r ih =>
      intro acc hlen; simp only [List.foldl_cons, evalPoly]
      rw [ih _ (by rw [insB_len, hlen]),
          evalBPoly_insB v (Nat.mod t.1 61) t.1 t.2 acc (by rw [hlen]; exact Nat.mod_lt _ (by omega))]
      ring
  simpa [ofSPolyF, evalBPoly_empty] using go p emptyBPoly (by simp [emptyBPoly])

/-- Bundled degree-bounded nonnegative `BPoly` predicate for concise chunk soundness proofs. -/
def NonnegBPolyF (v : ℕ → ℝ) (d : ℕ) (B : BPoly) : Prop :=
  BoundedBPoly d B ∧ 0 ≤ evalBPoly v B

lemma nbf_mono {v : ℕ → ℝ} {d₁ d₂ : ℕ} {B : BPoly} (hd : d₁ ≤ d₂)
    (h : NonnegBPolyF v d₁ B) : NonnegBPolyF v d₂ B :=
  ⟨⟨h.1.1, fun p hp t ht => ⟨(h.1.2 p hp t ht).1, le_trans (h.1.2 p hp t ht).2 hd⟩⟩, h.2⟩

lemma nbf_qBF {v : ℕ → ℝ} {sqs : List (ℤ × SPoly)} (h : checkWeightedSq1 sqs = true) :
    NonnegBPolyF v 2 (qBF sqs) := by
  have hspec : ∀ (xs : List (ℤ × SPoly)), (∀ x ∈ xs, 0 ≤ x.1 ∧ BoundedPoly 1 x.2) →
      BoundedPoly 2 (sumSqF xs) ∧ 0 ≤ evalPoly v (sumSqF xs) := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨fun _ h => (List.not_mem_nil h).elim, by simp [sumSqF, evalPoly]⟩
    | cons x r ih =>
      rcases x with ⟨w, L⟩; intro hxs
      have h1 := hxs (w, L) (List.mem_cons_self ..)
      obtain ⟨hbR, hnR⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      have hbSq := boundedPoly_sqPolyF (by omega) h1.2
      have hsc_b : BoundedPoly 2 ((sqPolyF L).map (fun t => (t.1, Int.mul w t.2))) := by
        intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact hbSq s hs
      have hsc_e : ∀ p : SPoly, evalPoly v (p.map (fun t => (t.1, Int.mul w t.2))) = (w : ℝ) * evalPoly v p := by
        intro p; induction p with
        | nil => simp [evalPoly]
        | cons t rr ihr => simp only [List.map_cons, evalPoly, ihr]; change ((w * t.2 : ℤ) : ℝ) * _ + _ = _; push_cast; ring
      refine ⟨boundedPoly_mergeAddF hsc_b hbR, ?_⟩
      rw [sumSqF, evalPoly_mergeAddF, hsc_e, evalPoly_sqPolyF v (by omega) h1.2]
      have hw : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast h1.1
      nlinarith [sq_nonneg (evalPoly v L)]
  obtain ⟨hb, hn⟩ := hspec sqs (weightedSq1_of_check h)
  exact ⟨boundedBPoly_ofSPolyF hb, by rw [qBF, evalBPoly_ofSPolyF]; exact hn⟩

lemma nbf_add {v : ℕ → ℝ} {d : ℕ} {A B : BPoly}
    (hA : NonnegBPolyF v d A) (hB : NonnegBPolyF v d B) :
    NonnegBPolyF v d (addBPolyF A B) :=
  ⟨boundedBPoly_addBPolyF hA.1 hB.1, by
    rw [evalBPoly_addBPolyF v (hA.1.1.trans hB.1.1.symm)]; exact add_nonneg hA.2 hB.2⟩

lemma nbf_addLB {v : ℕ → ℝ} {d : ℕ} {bs : List BPoly}
    (hbs : ∀ B ∈ bs, NonnegBPolyF v d B) : NonnegBPolyF v d (addLB bs) := by
  have go : ∀ (xs : List BPoly) (acc : BPoly), (∀ B ∈ xs, NonnegBPolyF v d B) →
      NonnegBPolyF v d acc → NonnegBPolyF v d (xs.foldl addBPolyF acc) := by
    intro xs; induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons B r ih =>
      intro acc hxs hacc
      exact ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) (nbf_add hacc (hxs B (List.mem_cons_self ..)))
  exact go bs emptyBPoly hbs ⟨boundedBPoly_empty d, by simp [evalBPoly_empty]⟩

lemma nbf_mulMon {v : ℕ → ℝ} {d : ℕ} (hd : 1 + d < 8) {m₀ : ℕ}
    (hm₀ : decide (m₀ < 8 ^ 16 ∧ sumDigits m₀ ≤ 1) = true) (hv0 : ∀ k, 0 ≤ v k)
    {B : BPoly} (hB : NonnegBPolyF v d B) :
    NonnegBPolyF v (1 + d) (mulMonB m₀ 1 B) := by
  have hm := of_decide_eq_true hm₀
  refine ⟨boundedBPoly_mulMonB hd hm 1 hB.1, ?_⟩
  rw [evalBPoly_mulMonB v hd hm 1 hB.1]
  simpa using mul_nonneg (evalMonom_nonneg hv0 m₀) hB.2

lemma nbf_mulQ0 {v : ℕ → ℝ} {d : ℕ} (hd : 1 + d < 8) (hQ : 0 ≤ evalPoly v cQ0)
    {B : BPoly} (hB : NonnegBPolyF v d B) : NonnegBPolyF v (1 + d) (mulQ0B B) := by
  unfold mulQ0B
  obtain ⟨hb, he⟩ := mul5B_spec v hd 1 8 64 512 4096 (by decide) (by decide) (by decide) (by decide) (by decide) (-2) 1 1 1 1 hB.1
  exact ⟨hb, by rw [he]; exact mul_nonneg hQ hB.2⟩

lemma nbf_mulQ1 {v : ℕ → ℝ} {d : ℕ} (hd : 1 + d < 8) (hQ : 0 ≤ evalPoly v cQ1)
    {B : BPoly} (hB : NonnegBPolyF v d B) : NonnegBPolyF v (1 + d) (mulQ1B B) := by
  unfold mulQ1B
  obtain ⟨hb, he⟩ := mul5B_spec v hd 1 8 64 512 4096 (by decide) (by decide) (by decide) (by decide) (by decide) 1 (-2) 1 1 1 hB.1
  exact ⟨hb, by rw [he]; exact mul_nonneg hQ hB.2⟩

lemma nbf_mulQ2 {v : ℕ → ℝ} {d : ℕ} (hd : 1 + d < 8) (hQ : 0 ≤ evalPoly v cQ2)
    {B : BPoly} (hB : NonnegBPolyF v d B) : NonnegBPolyF v (1 + d) (mulQ2B B) := by
  unfold mulQ2B
  obtain ⟨hb, he⟩ := mul5B_spec v hd 1 8 64 512 4096 (by decide) (by decide) (by decide) (by decide) (by decide) 1 1 (-2) 1 1 hB.1
  exact ⟨hb, by rw [he]; exact mul_nonneg hQ hB.2⟩

lemma nbf_mulQ3 {v : ℕ → ℝ} {d : ℕ} (hd : 1 + d < 8) (hQ : 0 ≤ evalPoly v cQ3)
    {B : BPoly} (hB : NonnegBPolyF v d B) : NonnegBPolyF v (1 + d) (mulQ3B B) := by
  unfold mulQ3B
  obtain ⟨hb, he⟩ := mul5B_spec v hd 1 8 64 512 4096 (by decide) (by decide) (by decide) (by decide) (by decide) 1 1 1 (-2) 1 hB.1
  exact ⟨hb, by rw [he]; exact mul_nonneg hQ hB.2⟩

lemma nbf_mulQ4 {v : ℕ → ℝ} {d : ℕ} (hd : 1 + d < 8) (hQ : 0 ≤ evalPoly v cQ4)
    {B : BPoly} (hB : NonnegBPolyF v d B) : NonnegBPolyF v (1 + d) (mulQ4B B) := by
  unfold mulQ4B
  obtain ⟨hb, he⟩ := mul5B_spec v hd 1 8 64 512 4096 (by decide) (by decide) (by decide) (by decide) (by decide) 1 1 1 1 (-2) hB.1
  exact ⟨hb, by rw [he]; exact mul_nonneg hQ hB.2⟩

lemma nbf_mulS0 {v : ℕ → ℝ} {d : ℕ} (hd : 1 + d < 8) (hS : 0 ≤ evalPoly v cS0)
    {B : BPoly} (hB : NonnegBPolyF v d B) : NonnegBPolyF v (1 + d) (mulS0B B) := by
  unfold mulS0B
  obtain ⟨hb, he⟩ := mulSiB_spec v hd 1 32768 262144 2097152 16777216 (by decide) (by decide) (by decide) (by decide) (by decide) hB.1
  exact ⟨hb, by rw [he]; exact mul_nonneg hS hB.2⟩

lemma nbf_mulS1 {v : ℕ → ℝ} {d : ℕ} (hd : 1 + d < 8) (hS : 0 ≤ evalPoly v cS1)
    {B : BPoly} (hB : NonnegBPolyF v d B) : NonnegBPolyF v (1 + d) (mulS1B B) := by
  unfold mulS1B
  obtain ⟨hb, he⟩ := mulSiB_spec v hd 8 32768 134217728 1073741824 8589934592 (by decide) (by decide) (by decide) (by decide) (by decide) hB.1
  exact ⟨hb, by rw [he]; exact mul_nonneg hS hB.2⟩

lemma nbf_mulS2 {v : ℕ → ℝ} {d : ℕ} (hd : 1 + d < 8) (hS : 0 ≤ evalPoly v cS2)
    {B : BPoly} (hB : NonnegBPolyF v d B) : NonnegBPolyF v (1 + d) (mulS2B B) := by
  unfold mulS2B
  obtain ⟨hb, he⟩ := mulSiB_spec v hd 64 262144 134217728 68719476736 549755813888 (by decide) (by decide) (by decide) (by decide) (by decide) hB.1
  exact ⟨hb, by rw [he]; exact mul_nonneg hS hB.2⟩

lemma nbf_mulS3 {v : ℕ → ℝ} {d : ℕ} (hd : 1 + d < 8) (hS : 0 ≤ evalPoly v cS3)
    {B : BPoly} (hB : NonnegBPolyF v d B) : NonnegBPolyF v (1 + d) (mulS3B B) := by
  unfold mulS3B
  obtain ⟨hb, he⟩ := mulSiB_spec v hd 512 2097152 1073741824 68719476736 4398046511104 (by decide) (by decide) (by decide) (by decide) (by decide) hB.1
  exact ⟨hb, by rw [he]; exact mul_nonneg hS hB.2⟩

lemma nbf_mulS4 {v : ℕ → ℝ} {d : ℕ} (hd : 1 + d < 8) (hS : 0 ≤ evalPoly v cS4)
    {B : BPoly} (hB : NonnegBPolyF v d B) : NonnegBPolyF v (1 + d) (mulS4B B) := by
  unfold mulS4B
  obtain ⟨hb, he⟩ := mulSiB_spec v hd 4096 16777216 8589934592 549755813888 4398046511104 (by decide) (by decide) (by decide) (by decide) (by decide) hB.1
  exact ⟨hb, by rw [he]; exact mul_nonneg hS hB.2⟩

end FastBPolyEngine

/-! ### 2. Strict Base-7 1-Step WL `S_5`-Orbit Canonicalizer (`canonWL`) & 4-Slice Splitting -/

section WLOrbitCanon

def edgeVarF : ℕ → ℕ → ℕ
  | 0, 1 => 5  | 1, 0 => 5  | 0, 2 => 6  | 2, 0 => 6
  | 0, 3 => 7  | 3, 0 => 7  | 0, 4 => 8  | 4, 0 => 8
  | 1, 2 => 9  | 2, 1 => 9  | 1, 3 => 10 | 3, 1 => 10
  | 1, 4 => 11 | 4, 1 => 11 | 2, 3 => 12 | 3, 2 => 12
  | 2, 4 => 13 | 4, 2 => 13 | 3, 4 => 14 | 4, 3 => 14
  | _, _ => 15

private lemma edgeVarF_eq_edgeVar : ∀ a b : Fin 5, edgeVarF a.val b.val = edgeVar a.val b.val := by
  decide

def varMap5F (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3 | 4 => f 4
  | 5 => edgeVarF (f 0) (f 1) | 6 => edgeVarF (f 0) (f 2)
  | 7 => edgeVarF (f 0) (f 3) | 8 => edgeVarF (f 0) (f 4)
  | 9 => edgeVarF (f 1) (f 2) | 10 => edgeVarF (f 1) (f 3)
  | 11 => edgeVarF (f 1) (f 4) | 12 => edgeVarF (f 2) (f 3)
  | 13 => edgeVarF (f 2) (f 4) | 14 => edgeVarF (f 3) (f 4)
  | k => k

private lemma varMap5F_eq_varMap5 {p : P5} (hp : isValidP5 p = true) (k : ℕ) :
    varMap5F (p5At p) k = varMap5 (p5At p) k := by
  have hlt : ∀ i : Fin 5, p5At p i.val < 5 := by
    rcases p with ⟨a, b, c, d, e⟩
    simp only [isValidP5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp
    intro i; fin_cases i <;> simp [p5At] <;> omega
  unfold varMap5F varMap5
  match k with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | 5 => exact edgeVarF_eq_edgeVar ⟨_, hlt 0⟩ ⟨_, hlt 1⟩
  | 6 => exact edgeVarF_eq_edgeVar ⟨_, hlt 0⟩ ⟨_, hlt 2⟩
  | 7 => exact edgeVarF_eq_edgeVar ⟨_, hlt 0⟩ ⟨_, hlt 3⟩
  | 8 => exact edgeVarF_eq_edgeVar ⟨_, hlt 0⟩ ⟨_, hlt 4⟩
  | 9 => exact edgeVarF_eq_edgeVar ⟨_, hlt 1⟩ ⟨_, hlt 2⟩
  | 10 => exact edgeVarF_eq_edgeVar ⟨_, hlt 1⟩ ⟨_, hlt 3⟩
  | 11 => exact edgeVarF_eq_edgeVar ⟨_, hlt 1⟩ ⟨_, hlt 4⟩
  | 12 => exact edgeVarF_eq_edgeVar ⟨_, hlt 2⟩ ⟨_, hlt 3⟩
  | 13 => exact edgeVarF_eq_edgeVar ⟨_, hlt 2⟩ ⟨_, hlt 4⟩
  | 14 => exact edgeVarF_eq_edgeVar ⟨_, hlt 3⟩ ⟨_, hlt 4⟩
  | k + 15 => rfl

def remapNZF (g : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, e) :: rest => Nat.add (Nat.mul e (pow8 (g k))) (remapNZF g rest)

private lemma pow8_eq_pow (k : ℕ) : pow8 k = 8 ^ k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | k + 16 => rfl

private lemma remapNZF_unpack_eq (g : ℕ → ℕ) :
    ∀ (fuel idx n : ℕ), remapNZF g (unpackMonomAux fuel idx n) = remapMonomAux g fuel idx n := by
  intro fuel; induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro idx n; unfold unpackMonomAux remapMonomAux; dsimp only
    split_ifs with h0 he
    · rfl
    · have he0 : n % 8 = 0 := by simpa using he
      rw [he0, zero_mul, zero_add, ih]
    · simp only [remapNZF, pow8_eq_pow, ih]; rfl

abbrev V5 := ℕ × ℕ × ℕ × ℕ × ℕ

def pow7 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 7 | 3 => 49 | 4 => 343 | 5 => 2401 | 6 => 16807 | _ => 117649

def vertSig1Aux : List (ℕ × ℕ) → V5 → V5
  | [], s => s
  | (k, e) :: rest, (s0, s1, s2, s3, s4) =>
    match k with
    | 0 => vertSig1Aux rest (Nat.add s0 (Nat.mul e 16384), s1, s2, s3, s4)
    | 1 => vertSig1Aux rest (s0, Nat.add s1 (Nat.mul e 16384), s2, s3, s4)
    | 2 => vertSig1Aux rest (s0, s1, Nat.add s2 (Nat.mul e 16384), s3, s4)
    | 3 => vertSig1Aux rest (s0, s1, s2, Nat.add s3 (Nat.mul e 16384), s4)
    | 4 => vertSig1Aux rest (s0, s1, s2, s3, Nat.add s4 (Nat.mul e 16384))
    | 5 => let p := pow7 e; vertSig1Aux rest (Nat.add s0 p, Nat.add s1 p, s2, s3, s4)
    | 6 => let p := pow7 e; vertSig1Aux rest (Nat.add s0 p, s1, Nat.add s2 p, s3, s4)
    | 7 => let p := pow7 e; vertSig1Aux rest (Nat.add s0 p, s1, s2, Nat.add s3 p, s4)
    | 8 => let p := pow7 e; vertSig1Aux rest (Nat.add s0 p, s1, s2, s3, Nat.add s4 p)
    | 9 => let p := pow7 e; vertSig1Aux rest (s0, Nat.add s1 p, Nat.add s2 p, s3, s4)
    | 10 => let p := pow7 e; vertSig1Aux rest (s0, Nat.add s1 p, s2, Nat.add s3 p, s4)
    | 11 => let p := pow7 e; vertSig1Aux rest (s0, Nat.add s1 p, s2, s3, Nat.add s4 p)
    | 12 => let p := pow7 e; vertSig1Aux rest (s0, s1, Nat.add s2 p, Nat.add s3 p, s4)
    | 13 => let p := pow7 e; vertSig1Aux rest (s0, s1, Nat.add s2 p, s3, Nat.add s4 p)
    | 14 => let p := pow7 e; vertSig1Aux rest (s0, s1, s2, Nat.add s3 p, Nat.add s4 p)
    | _ => vertSig1Aux rest (s0, s1, s2, s3, s4)

def vertSig2Aux (r0 r1 r2 r3 r4 : ℕ) : List (ℕ × ℕ) → V5 → V5
  | [], s => s
  | (k, e) :: rest, (s0, s1, s2, s3, s4) =>
    match k with
    | 5 => vertSig2Aux r0 r1 r2 r3 r4 rest (Nat.add s0 (Nat.mul e r1), Nat.add s1 (Nat.mul e r0), s2, s3, s4)
    | 6 => vertSig2Aux r0 r1 r2 r3 r4 rest (Nat.add s0 (Nat.mul e r2), s1, Nat.add s2 (Nat.mul e r0), s3, s4)
    | 7 => vertSig2Aux r0 r1 r2 r3 r4 rest (Nat.add s0 (Nat.mul e r3), s1, s2, Nat.add s3 (Nat.mul e r0), s4)
    | 8 => vertSig2Aux r0 r1 r2 r3 r4 rest (Nat.add s0 (Nat.mul e r4), s1, s2, s3, Nat.add s4 (Nat.mul e r0))
    | 9 => vertSig2Aux r0 r1 r2 r3 r4 rest (s0, Nat.add s1 (Nat.mul e r2), Nat.add s2 (Nat.mul e r1), s3, s4)
    | 10 => vertSig2Aux r0 r1 r2 r3 r4 rest (s0, Nat.add s1 (Nat.mul e r3), s2, Nat.add s3 (Nat.mul e r1), s4)
    | 11 => vertSig2Aux r0 r1 r2 r3 r4 rest (s0, Nat.add s1 (Nat.mul e r4), s2, s3, Nat.add s4 (Nat.mul e r1))
    | 12 => vertSig2Aux r0 r1 r2 r3 r4 rest (s0, s1, Nat.add s2 (Nat.mul e r3), Nat.add s3 (Nat.mul e r2), s4)
    | 13 => vertSig2Aux r0 r1 r2 r3 r4 rest (s0, s1, Nat.add s2 (Nat.mul e r4), s3, Nat.add s4 (Nat.mul e r2))
    | 14 => vertSig2Aux r0 r1 r2 r3 r4 rest (s0, s1, s2, Nat.add s3 (Nat.mul e r4), Nat.add s4 (Nat.mul e r3))
    | _ => vertSig2Aux r0 r1 r2 r3 r4 rest (s0, s1, s2, s3, s4)

abbrev Sig5 := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

def c01 : Sig5 → Sig5 | (a, b, c, d, e) => match Nat.blt b.2 a.2 with | true => (b, a, c, d, e) | false => (a, b, c, d, e)
def c23 : Sig5 → Sig5 | (a, b, c, d, e) => match Nat.blt d.2 c.2 with | true => (a, b, d, c, e) | false => (a, b, c, d, e)
def c02 : Sig5 → Sig5 | (a, b, c, d, e) => match Nat.blt c.2 a.2 with | true => (c, b, a, d, e) | false => (a, b, c, d, e)
def c13 : Sig5 → Sig5 | (a, b, c, d, e) => match Nat.blt d.2 b.2 with | true => (a, d, c, b, e) | false => (a, b, c, d, e)
def c12 : Sig5 → Sig5 | (a, b, c, d, e) => match Nat.blt c.2 b.2 with | true => (a, c, b, d, e) | false => (a, b, c, d, e)
def c34 : Sig5 → Sig5 | (a, b, c, d, e) => match Nat.blt e.2 d.2 with | true => (a, b, c, e, d) | false => (a, b, c, d, e)

def sort5Fast (s0 s1 s2 s3 s4 : ℕ) : Sig5 :=
  c01 (c12 (c23 (c34 (c12 (c13 (c02 (c23 (c01 ((0, s0), (1, s1), (2, s2), (3, s3), (4, s4))))))))))

private def sig5Idx (x : Sig5) : P5 := (x.1.1, x.2.1.1, x.2.2.1.1, x.2.2.2.1.1, x.2.2.2.2.1)

private lemma isValidP5_sort5Fast (s0 s1 s2 s3 s4 : ℕ) :
    isValidP5 (sig5Idx (sort5Fast s0 s1 s2 s3 s4)) = true := by
  have h01 : ∀ x, isValidP5 (sig5Idx x) = true → isValidP5 (sig5Idx (c01 x)) = true := by
    rintro ⟨⟨a,_⟩,⟨b,_⟩,⟨c,_⟩,⟨d,_⟩,⟨e,_⟩⟩ h; unfold c01; dsimp only; cases Nat.blt _ _
    · exact h
    · dsimp only [sig5Idx, isValidP5] at h ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢; omega
  have h23 : ∀ x, isValidP5 (sig5Idx x) = true → isValidP5 (sig5Idx (c23 x)) = true := by
    rintro ⟨⟨a,_⟩,⟨b,_⟩,⟨c,_⟩,⟨d,_⟩,⟨e,_⟩⟩ h; unfold c23; dsimp only; cases Nat.blt _ _
    · exact h
    · dsimp only [sig5Idx, isValidP5] at h ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢; omega
  have h02 : ∀ x, isValidP5 (sig5Idx x) = true → isValidP5 (sig5Idx (c02 x)) = true := by
    rintro ⟨⟨a,_⟩,⟨b,_⟩,⟨c,_⟩,⟨d,_⟩,⟨e,_⟩⟩ h; unfold c02; dsimp only; cases Nat.blt _ _
    · exact h
    · dsimp only [sig5Idx, isValidP5] at h ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢; omega
  have h13 : ∀ x, isValidP5 (sig5Idx x) = true → isValidP5 (sig5Idx (c13 x)) = true := by
    rintro ⟨⟨a,_⟩,⟨b,_⟩,⟨c,_⟩,⟨d,_⟩,⟨e,_⟩⟩ h; unfold c13; dsimp only; cases Nat.blt _ _
    · exact h
    · dsimp only [sig5Idx, isValidP5] at h ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢; omega
  have h12 : ∀ x, isValidP5 (sig5Idx x) = true → isValidP5 (sig5Idx (c12 x)) = true := by
    rintro ⟨⟨a,_⟩,⟨b,_⟩,⟨c,_⟩,⟨d,_⟩,⟨e,_⟩⟩ h; unfold c12; dsimp only; cases Nat.blt _ _
    · exact h
    · dsimp only [sig5Idx, isValidP5] at h ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢; omega
  have h34 : ∀ x, isValidP5 (sig5Idx x) = true → isValidP5 (sig5Idx (c34 x)) = true := by
    rintro ⟨⟨a,_⟩,⟨b,_⟩,⟨c,_⟩,⟨d,_⟩,⟨e,_⟩⟩ h; unfold c34; dsimp only; cases Nat.blt _ _
    · exact h
    · dsimp only [sig5Idx, isValidP5] at h ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢; omega
  have hinit : isValidP5 (sig5Idx ((0, s0), (1, s1), (2, s2), (3, s3), (4, s4))) = true := by
    change isValidP5 (0, 1, 2, 3, 4) = true; decide
  exact h01 _ (h12 _ (h23 _ (h34 _ (h12 _ (h13 _ (h02 _ (h23 _ (h01 _ hinit))))))))

def nzEq (x y : ℕ) : Bool :=
  match x == 0 with | true => false | false => x == y

def patPermsWL (b01 b12 b23 b34 : Bool) : List P5 :=
  match b01, b12, b23, b34 with
  | false, false, false, false => [(0, 1, 2, 3, 4)]
  | true,  false, false, false => [(0, 1, 2, 3, 4), (1, 0, 2, 3, 4)]
  | false, true,  false, false => [(0, 1, 2, 3, 4), (0, 2, 1, 3, 4)]
  | false, false, true,  false => [(0, 1, 2, 3, 4), (0, 1, 3, 2, 4)]
  | false, false, false, true  => [(0, 1, 2, 3, 4), (0, 1, 2, 4, 3)]
  | true,  false, true,  false => (permsOf2 0 1).flatMap (fun (a, b) => (permsOf2 2 3).map (fun (c, d) => (a, b, c, d, 4)))
  | true,  false, false, true  => (permsOf2 0 1).flatMap (fun (a, b) => (permsOf2 3 4).map (fun (d, e) => (a, b, 2, d, e)))
  | false, true,  false, true  => (permsOf2 1 2).flatMap (fun (b, c) => (permsOf2 3 4).map (fun (d, e) => (0, b, c, d, e)))
  | true,  true,  false, false => (permsOf3 0 1 2).map (fun (a, b, c) => (a, b, c, 3, 4))
  | false, true,  true,  false => (permsOf3 1 2 3).map (fun (b, c, d) => (0, b, c, d, 4))
  | false, false, true,  true  => (permsOf3 2 3 4).map (fun (c, d, e) => (0, 1, c, d, e))
  | true,  true,  false, true  => (permsOf3 0 1 2).flatMap (fun (a, b, c) => (permsOf2 3 4).map (fun (d, e) => (a, b, c, d, e)))
  | true,  false, true,  true  => (permsOf2 0 1).flatMap (fun (a, b) => (permsOf3 2 3 4).map (fun (c, d, e) => (a, b, c, d, e)))
  | true,  true,  true,  false => (permsOf4 0 1 2 3).map (fun (a, b, c, d) => (a, b, c, d, 4))
  | _,     true,  true,  true  => (permsOf4 1 2 3 4).map (fun (b, c, d, e) => (0, b, c, d, e))

private lemma patPermsWL_valid :
    ∀ b01 b12 b23 b34 : Bool,
      patPermsWL b01 b12 b23 b34 ≠ [] ∧ ∀ q ∈ patPermsWL b01 b12 b23 b34, isValidP5 q = true := by
  decide

private lemma isValidP5_inv_comp {a q : P5} (ha : isValidP5 a = true) (hq : isValidP5 q = true) :
    isValidP5 (invP5 (compP5 a q)) = true := by
  obtain ⟨σa, hσa⟩ := validP5_to_perm ha
  obtain ⟨σq, hσq⟩ := validP5_to_perm hq
  let τ : Equiv.Perm (Fin 5) := σa * σq
  have ha_at : ∀ i : Fin 5, p5At a i.val = (σa i).val := fun i => by
    have := hσa i.val; fin_cases i <;> simpa [varMap5, permIdx5] using this
  have hq0 : q.1 = (σq 0).val := by simpa [varMap5, permIdx5, p5At] using hσq 0
  have hq1 : q.2.1 = (σq 1).val := by simpa [varMap5, permIdx5, p5At] using hσq 1
  have hq2 : q.2.2.1 = (σq 2).val := by simpa [varMap5, permIdx5, p5At] using hσq 2
  have hq3 : q.2.2.2.1 = (σq 3).val := by simpa [varMap5, permIdx5, p5At] using hσq 3
  have hq4 : q.2.2.2.2 = (σq 4).val := by simpa [varMap5, permIdx5, p5At] using hσq 4
  have hc : ∀ i : Fin 5, p5At (compP5 a q) i.val = (τ i).val := fun i => by
    fin_cases i
    · change p5At a q.1 = (σa (σq 0)).val; rw [hq0, ha_at (σq 0)]
    · change p5At a q.2.1 = (σa (σq 1)).val; rw [hq1, ha_at (σq 1)]
    · change p5At a q.2.2.1 = (σa (σq 2)).val; rw [hq2, ha_at (σq 2)]
    · change p5At a q.2.2.2.1 = (σa (σq 3)).val; rw [hq3, ha_at (σq 3)]
    · change p5At a q.2.2.2.2 = (σa (σq 4)).val; rw [hq4, ha_at (σq 4)]
  have hinv : ∀ j : Fin 5, posInP5 (compP5 a q) j.val = (τ.symm j).val := by
    intro j
    have h0 : (compP5 a q).1 = (τ 0).val := hc 0
    have h1 : (compP5 a q).2.1 = (τ 1).val := hc 1
    have h2 : (compP5 a q).2.2.1 = (τ 2).val := hc 2
    have h3 : (compP5 a q).2.2.2.1 = (τ 3).val := hc 3
    generalize hk : τ.symm j = k
    have hkj : (τ k).val = j.val := by rw [← hk]; exact congrArg Fin.val (τ.apply_symm_apply j)
    have hne : ∀ x y : Fin 5, x ≠ y → (τ x).val ≠ (τ y).val := fun x y h heq => h (τ.injective (Fin.ext heq))
    unfold posInP5; rw [h0, h1, h2, h3, ← hkj]
    fin_cases k
    · simp
    · simp [hne 1 0 (by decide)]
    · simp [hne 2 0 (by decide), hne 2 1 (by decide)]
    · simp [hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)]
    · simp [hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide)]
  have hi0 : posInP5 (compP5 a q) 0 = (τ.symm 0).val := hinv 0
  have hi1 : posInP5 (compP5 a q) 1 = (τ.symm 1).val := hinv 1
  have hi2 : posInP5 (compP5 a q) 2 = (τ.symm 2).val := hinv 2
  have hi3 : posInP5 (compP5 a q) 3 = (τ.symm 3).val := hinv 3
  have hi4 : posInP5 (compP5 a q) 4 = (τ.symm 4).val := hinv 4
  unfold invP5 isValidP5; dsimp only
  rw [hi0, hi1, hi2, hi3, hi4]
  have hl : ∀ j : Fin 5, (τ.symm j).val < 5 := fun j => (τ.symm j).isLt
  have hn : ∀ i j : Fin 5, i ≠ j → (τ.symm i).val ≠ (τ.symm j).val := fun i j h heq =>
    h (τ.symm.injective (Fin.ext heq))
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl 0, hl 1⟩, hl 2⟩, hl 3⟩, hl 4⟩,
    hn 0 1 (by decide)⟩, hn 0 2 (by decide)⟩, hn 0 3 (by decide)⟩, hn 0 4 (by decide)⟩,
    hn 1 2 (by decide)⟩, hn 1 3 (by decide)⟩, hn 1 4 (by decide)⟩,
    hn 2 3 (by decide)⟩, hn 2 4 (by decide)⟩, hn 3 4 (by decide)⟩

def bestPermWL (nz : List (ℕ × ℕ)) (a : P5) (cur : ℕ) : List P5 → ℕ
  | [] => cur
  | q :: rest =>
    let val := remapNZF (varMap5F (p5At (invP5 (compP5 a q)))) nz
    bestPermWL nz a (match Nat.blt val cur with | true => val | false => cur) rest

def canonWL (m : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | _ =>
    let nz := unpackMonom m
    match vertSig1Aux nz (0, 0, 0, 0, 0) with
    | (r0, r1, r2, r3, r4) =>
      match vertSig2Aux r0 r1 r2 r3 r4 nz
        (Nat.mul r0 65536, Nat.mul r1 65536, Nat.mul r2 65536, Nat.mul r3 65536, Nat.mul r4 65536) with
      | (u0, u1, u2, u3, u4) =>
        match sort5Fast u0 u1 u2 u3 u4 with
        | ((a0, v0), (a1, v1), (a2, v2), (a3, v3), (a4, v4)) =>
          let a : P5 := (a0, a1, a2, a3, a4)
          match patPermsWL (nzEq v0 v1) (nzEq v1 v2) (nzEq v2 v3) (nzEq v3 v4) with
          | [] => m
          | q0 :: qs => bestPermWL nz a (remapNZF (varMap5F (p5At (invP5 (compP5 a q0)))) nz) qs

private lemma bestPermWL_in_orbit (m : ℕ) (a : P5) (ha : isValidP5 a = true) :
    ∀ (qs : List P5) (cur : ℕ),
      (∃ σ : Equiv.Perm (Fin 5), remapMonom (permIdx5 σ) m = cur) →
      (∀ q ∈ qs, isValidP5 q = true) →
      ∃ σ : Equiv.Perm (Fin 5), remapMonom (permIdx5 σ) m = bestPermWL (unpackMonom m) a cur qs := by
  intro qs; induction qs with
  | nil => intro cur hcur _; exact hcur
  | cons q rest ih =>
    intro cur hcur hqs
    have hq := hqs q (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, isValidP5 r = true := fun r hr => hqs r (List.mem_cons_of_mem _ hr)
    have hinv := isValidP5_inv_comp ha hq
    obtain ⟨σq, hσq⟩ := validP5_to_perm hinv
    have hval : remapNZF (varMap5F (p5At (invP5 (compP5 a q)))) (unpackMonom m) = remapMonom (permIdx5 σq) m := by
      have hfun : varMap5F (p5At (invP5 (compP5 a q))) = permIdx5 σq := by
        funext k; rw [varMap5F_eq_varMap5 hinv k, hσq k]
      rw [hfun]; exact remapNZF_unpack_eq (permIdx5 σq) 16 0 m
    unfold bestPermWL; dsimp only
    cases Nat.blt _ cur
    · exact ih cur hcur hrest
    · exact ih _ ⟨σq, hval.symm⟩ hrest

lemma canonWL_in_orbit (m : ℕ) : ∃ σ : Equiv.Perm (Fin 5), remapMonom (permIdx5 σ) m = canonWL m := by
  cases m with
  | zero => exact ⟨1, by rfl⟩
  | succ m' =>
    unfold canonWL; dsimp only
    generalize h1 : vertSig1Aux (unpackMonom (m' + 1)) (0, 0, 0, 0, 0) = s1
    rcases s1 with ⟨r0, r1, r2, r3, r4⟩
    generalize h2 : vertSig2Aux r0 r1 r2 r3 r4 (unpackMonom (m' + 1))
      (Nat.mul r0 65536, Nat.mul r1 65536, Nat.mul r2 65536, Nat.mul r3 65536, Nat.mul r4 65536) = s2
    rcases s2 with ⟨u0, u1, u2, u3, u4⟩
    have hvalid_sort := isValidP5_sort5Fast u0 u1 u2 u3 u4
    generalize hs : sort5Fast u0 u1 u2 u3 u4 = sorted at hvalid_sort ⊢
    rcases sorted with ⟨⟨a0, v0⟩, ⟨a1, v1⟩, ⟨a2, v2⟩, ⟨a3, v3⟩, ⟨a4, v4⟩⟩
    have ha : isValidP5 (a0, a1, a2, a3, a4) = true := hvalid_sort
    obtain ⟨hne, hpat⟩ := patPermsWL_valid (nzEq v0 v1) (nzEq v1 v2) (nzEq v2 v3) (nzEq v3 v4)
    cases hp : patPermsWL (nzEq v0 v1) (nzEq v1 v2) (nzEq v2 v3) (nzEq v3 v4) with
    | nil => exact absurd hp hne
    | cons q0 qs =>
      have hq0 : isValidP5 q0 = true := hpat q0 (by rw [hp]; exact List.mem_cons_self ..)
      have hqs : ∀ q ∈ qs, isValidP5 q = true := fun q hq => hpat q (by rw [hp]; exact List.mem_cons_of_mem _ hq)
      have hinv := isValidP5_inv_comp ha hq0
      obtain ⟨σ0, hσ0⟩ := validP5_to_perm hinv
      have hinit : remapMonom (permIdx5 σ0) (m' + 1) =
          remapNZF (varMap5F (p5At (invP5 (compP5 (a0, a1, a2, a3, a4) q0)))) (unpackMonom (m' + 1)) := by
        have hfun : varMap5F (p5At (invP5 (compP5 (a0, a1, a2, a3, a4) q0))) = permIdx5 σ0 := by
          funext k; rw [varMap5F_eq_varMap5 hinv k, hσ0 k]
        rw [hfun]; exact (remapNZF_unpack_eq (permIdx5 σ0) 16 0 (m' + 1)).symm
      exact bestPermWL_in_orbit (m' + 1) (a0, a1, a2, a3, a4) ha qs _ ⟨σ0, hinit⟩ hqs

def mergePairsF : List SPoly → List SPoly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => mergeAddF p q :: mergePairsF rest

def mergeAllF : ℕ → List SPoly → SPoly
  | 0, ps => ps.foldl mergeAddF []
  | fuel + 1, ps =>
    match ps with
    | [] => []
    | [p] => p
    | _ => mergeAllF fuel (mergePairsF ps)

private lemma avgOrbitPoly_foldl_mergeAddF (v : ℕ → ℝ) :
    ∀ (ps : List SPoly) (acc : SPoly),
      avgOrbitPoly (ps.foldl mergeAddF acc) v = avgOrbitPoly acc v + (ps.map (fun p => avgOrbitPoly p v)).sum
  | [], acc => by simp
  | p :: rest, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [avgOrbitPoly_foldl_mergeAddF v rest (mergeAddF acc p), avgOrbitPoly_mergeAddF]; ring

private lemma avgOrbitPoly_mergePairsF (v : ℕ → ℝ) :
    ∀ (ps : List SPoly),
      ((mergePairsF ps).map (fun p => avgOrbitPoly p v)).sum = (ps.map (fun p => avgOrbitPoly p v)).sum
  | [] => rfl
  | [p] => rfl
  | p :: q :: rest => by
    simp only [mergePairsF, List.map_cons, List.sum_cons, avgOrbitPoly_mergeAddF, avgOrbitPoly_mergePairsF v rest]; ring

lemma avgOrbitPoly_mergeAllF (v : ℕ → ℝ) :
    ∀ (fuel : ℕ) (ps : List SPoly),
      avgOrbitPoly (mergeAllF fuel ps) v = (ps.map (fun p => avgOrbitPoly p v)).sum
  | 0, ps => by simpa [mergeAllF, avgOrbitPoly, evalPoly] using avgOrbitPoly_foldl_mergeAddF v ps []
  | fuel + 1, [] => by simp [mergeAllF, avgOrbitPoly, evalPoly]
  | fuel + 1, [p] => by simp [mergeAllF]
  | fuel + 1, p :: q :: rest => by
    change avgOrbitPoly (mergeAllF fuel (mergePairsF (p :: q :: rest))) v = _
    rw [avgOrbitPoly_mergeAllF v fuel, avgOrbitPoly_mergePairsF]

def canonSPolyWL (p : SPoly) : SPoly :=
  mergeAllF 10 (p.map (fun t => [(canonWL t.1, t.2)]))

def canonBPolyWL (bs : BPoly) : SPoly :=
  mergeAllF 8 (bs.map canonSPolyWL)

lemma avgOrbitPoly_canonSPolyWL (v : ℕ → ℝ) {d : ℕ} (hd : d < 8) :
    ∀ {p : SPoly}, BoundedPoly d p → avgOrbitPoly (canonSPolyWL p) v = avgOrbitPoly p v := by
  intro p hp
  unfold canonSPolyWL; rw [avgOrbitPoly_mergeAllF]
  induction p with
  | nil => simp [avgOrbitPoly, evalPoly]
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    have hm := hp (m, c) (List.mem_cons_self ..); dsimp only at hm
    have hrest : BoundedPoly d rest := fun u hu => hp u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons, List.sum_cons, avgOrbitPoly_cons]
    rw [ih hrest]
    obtain ⟨σ, hσ⟩ := canonWL_in_orbit m
    have horb : avgOrbit (canonWL m) v = avgOrbit m v := by
      rw [← hσ]; exact avgOrbit_remapMonom σ v (by omega)
    simp [avgOrbitPoly, evalPoly, horb]

lemma avgOrbitBPoly_canonBPolyWL (v : ℕ → ℝ) {d : ℕ} (hd : d < 8) :
    ∀ {bs : BPoly}, (∀ p ∈ bs, BoundedPoly d p) →
      avgOrbitPoly (canonBPolyWL bs) v = avgOrbitBPoly bs v := by
  intro bs hbs
  unfold canonBPolyWL; rw [avgOrbitPoly_mergeAllF]
  induction bs with
  | nil => simp [avgOrbitBPoly, evalBPoly]
  | cons p rest ih =>
    have hp := hbs p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, BoundedPoly d q := fun q hq => hbs q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons]
    rw [avgOrbitPoly_canonSPolyWL v hd hp, ih hrest]
    unfold avgOrbitPoly avgOrbitBPoly evalBPoly
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]; ring

lemma avgOrbitBPoly_append (a b : BPoly) (v : ℕ → ℝ) :
    avgOrbitBPoly (a ++ b) v = avgOrbitBPoly a v + avgOrbitBPoly b v := by
  unfold avgOrbitBPoly evalBPoly
  simp only [List.map_append, List.sum_append, Finset.sum_add_distrib]; ring

lemma avgOrbitBPoly_split4 (bs : BPoly) (v : ℕ → ℝ) :
    avgOrbitBPoly bs v =
      avgOrbitBPoly (bs.take 15) v + avgOrbitBPoly ((bs.drop 15).take 15) v +
      avgOrbitBPoly ((bs.drop 30).take 15) v + avgOrbitBPoly (bs.drop 45) v := by
  have h1 : bs = bs.take 15 ++ bs.drop 15 := (List.take_append_drop 15 bs).symm
  have h2 : bs.drop 15 = (bs.drop 15).take 15 ++ bs.drop 30 := by
    simpa [List.drop_drop] using (List.take_append_drop 15 (bs.drop 15)).symm
  have h3 : bs.drop 30 = (bs.drop 30).take 15 ++ bs.drop 45 := by
    simpa [List.drop_drop] using (List.take_append_drop 15 (bs.drop 30)).symm
  conv_lhs => rw [h1, avgOrbitBPoly_append, h2, avgOrbitBPoly_append, h3, avgOrbitBPoly_append]
  ring

lemma avgOrbitBPoly_nonneg_of_nbf {v : ℕ → ℝ} {d : ℕ} {B : BPoly}
    (h : ∀ τ : Equiv.Perm (Fin 5), NonnegBPolyF (permVars τ v) d B) :
    0 ≤ avgOrbitBPoly B v := by
  unfold avgOrbitBPoly
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun τ _ => (h τ).2)

end WLOrbitCanon

/-! ### 3. Compact Orbit-Collapsed `120 * (F_univ - 2/5)` (`1,755` Raw Terms → `106`-Term `certS_fOrb`) -/

section CompactFOrb

def mulS0cB (bs : BPoly) : BPoly :=
  addBPolyF bs (addBPolyF (mulMonB 1 (-1) bs) (mulMonB 32768 (-4) bs))

def mulS1cB (bs : BPoly) : BPoly :=
  addBPolyF (addBPolyF bs (mulMonB 8 (-1) bs))
    (addBPolyF (mulMonB 32768 (-1) bs) (mulMonB 134217728 (-3) bs))

def mulS1p01cB (bs : BPoly) : BPoly :=
  addBPolyF bs (addBPolyF (mulMonB 8 (-1) bs) (mulMonB 134217728 (-3) bs))

def mulS2cB : BPoly → BPoly :=
  mul5B 0 64 262144 134217728 68719476736 1 (-1) (-1) (-1) (-2)

def mulS2p02cB (bs : BPoly) : BPoly :=
  addBPolyF (addBPolyF bs (mulMonB 64 (-1) bs))
    (addBPolyF (mulMonB 134217728 (-1) bs) (mulMonB 68719476736 (-2) bs))

def mulS3p03B : BPoly → BPoly :=
  mul5B 0 512 1073741824 68719476736 4398046511104 1 (-1) (-1) (-1) (-1)

def mulS4p04B : BPoly → BPoly :=
  mul5B 0 4096 8589934592 549755813888 4398046511104 1 (-1) (-1) (-1) (-1)

def certS_fCompactB : BPoly :=
  let tCore := mulS3B (mulS4B (mulS2cB (addLB [
    mulS0cB (mulS1cB (ofSPolyF [(0, 120)])),
    mulS1cB (ofSPolyF [(0, -600)]),
    ofSPolyF [(32768, -1200)]])))
  let tP1 := mulS3p03B (mulS4p04B (mulS2p02cB (mulS1p01cB (ofSPolyF [(0, 600)]))))
  let tMatch := mulS4B (ofSPolyF [(68719509504, 1800)])
  let tRest := ofSPolyF [(0, -48), (1, 200), (2, -25), (9, -100), (618475323392, 3600)]
  addLB [tCore, tP1, tMatch, tRest]

private lemma mulS0cB_spec (v : ℕ → ℝ) {d : ℕ} (hd : 1 + d < 8) {bs : BPoly} (hbs : BoundedBPoly d bs) :
    BoundedBPoly (1 + d) (mulS0cB bs) ∧
    evalBPoly v (mulS0cB bs) = (1 - v 0 - 4 * v 5) * evalBPoly v bs := by
  have hb0 : BoundedBPoly (1 + d) bs := ⟨hbs.1, fun p hp t ht => ⟨(hbs.2 p hp t ht).1, le_trans (hbs.2 p hp t ht).2 (by omega)⟩⟩
  have hb1 := boundedBPoly_mulMonB hd (m₀ := 1) (by decide) (-1) hbs
  have hb2 := boundedBPoly_mulMonB hd (m₀ := 32768) (by decide) (-4) hbs
  have hb12 := boundedBPoly_addBPolyF hb1 hb2
  refine ⟨boundedBPoly_addBPolyF hb0 hb12, ?_⟩
  unfold mulS0cB
  rw [evalBPoly_addBPolyF v (hb0.1.trans hb12.1.symm), evalBPoly_addBPolyF v (hb1.1.trans hb2.1.symm),
      evalBPoly_mulMonB v hd (by decide) (-1) hbs, evalBPoly_mulMonB v hd (by decide) (-4) hbs]
  have hm1 : evalMonom v 1 = v 0 := by simp [evalMonom, evalMonomAux]
  have hm5 : evalMonom v 32768 = v 5 := by simp [evalMonom, evalMonomAux]
  rw [hm1, hm5]; push_cast; ring

private lemma mulS1cB_spec (v : ℕ → ℝ) {d : ℕ} (hd : 1 + d < 8) {bs : BPoly} (hbs : BoundedBPoly d bs) :
    BoundedBPoly (1 + d) (mulS1cB bs) ∧
    evalBPoly v (mulS1cB bs) = (1 - v 1 - v 5 - 3 * v 9) * evalBPoly v bs := by
  have hb0 : BoundedBPoly (1 + d) bs := ⟨hbs.1, fun p hp t ht => ⟨(hbs.2 p hp t ht).1, le_trans (hbs.2 p hp t ht).2 (by omega)⟩⟩
  have hb1 := boundedBPoly_mulMonB hd (m₀ := 8) (by decide) (-1) hbs
  have hb2 := boundedBPoly_mulMonB hd (m₀ := 32768) (by decide) (-1) hbs
  have hb3 := boundedBPoly_mulMonB hd (m₀ := 134217728) (by decide) (-3) hbs
  have hb01 := boundedBPoly_addBPolyF hb0 hb1
  have hb23 := boundedBPoly_addBPolyF hb2 hb3
  refine ⟨boundedBPoly_addBPolyF hb01 hb23, ?_⟩
  unfold mulS1cB
  rw [evalBPoly_addBPolyF v (hb01.1.trans hb23.1.symm), evalBPoly_addBPolyF v (hb0.1.trans hb1.1.symm),
      evalBPoly_addBPolyF v (hb2.1.trans hb3.1.symm),
      evalBPoly_mulMonB v hd (by decide) (-1) hbs, evalBPoly_mulMonB v hd (by decide) (-1) hbs,
      evalBPoly_mulMonB v hd (by decide) (-3) hbs]
  have h1 : evalMonom v 8 = v 1 := by simp [evalMonom, evalMonomAux]
  have h5 : evalMonom v 32768 = v 5 := by simp [evalMonom, evalMonomAux]
  have h9 : evalMonom v 134217728 = v 9 := by simp [evalMonom, evalMonomAux]
  rw [h1, h5, h9]; push_cast; ring

private lemma mulS1p01cB_spec (v : ℕ → ℝ) {d : ℕ} (hd : 1 + d < 8) {bs : BPoly} (hbs : BoundedBPoly d bs) :
    BoundedBPoly (1 + d) (mulS1p01cB bs) ∧
    evalBPoly v (mulS1p01cB bs) = (1 - v 1 - 3 * v 9) * evalBPoly v bs := by
  have hb0 : BoundedBPoly (1 + d) bs := ⟨hbs.1, fun p hp t ht => ⟨(hbs.2 p hp t ht).1, le_trans (hbs.2 p hp t ht).2 (by omega)⟩⟩
  have hb1 := boundedBPoly_mulMonB hd (m₀ := 8) (by decide) (-1) hbs
  have hb2 := boundedBPoly_mulMonB hd (m₀ := 134217728) (by decide) (-3) hbs
  have hb12 := boundedBPoly_addBPolyF hb1 hb2
  refine ⟨boundedBPoly_addBPolyF hb0 hb12, ?_⟩
  unfold mulS1p01cB
  rw [evalBPoly_addBPolyF v (hb0.1.trans hb12.1.symm), evalBPoly_addBPolyF v (hb1.1.trans hb2.1.symm),
      evalBPoly_mulMonB v hd (by decide) (-1) hbs, evalBPoly_mulMonB v hd (by decide) (-3) hbs]
  have h1 : evalMonom v 8 = v 1 := by simp [evalMonom, evalMonomAux]
  have h9 : evalMonom v 134217728 = v 9 := by simp [evalMonom, evalMonomAux]
  rw [h1, h9]; push_cast; ring

private lemma mulS2p02cB_spec (v : ℕ → ℝ) {d : ℕ} (hd : 1 + d < 8) {bs : BPoly} (hbs : BoundedBPoly d bs) :
    BoundedBPoly (1 + d) (mulS2p02cB bs) ∧
    evalBPoly v (mulS2p02cB bs) = (1 - v 2 - v 9 - 2 * v 12) * evalBPoly v bs := by
  have hb0 : BoundedBPoly (1 + d) bs := ⟨hbs.1, fun p hp t ht => ⟨(hbs.2 p hp t ht).1, le_trans (hbs.2 p hp t ht).2 (by omega)⟩⟩
  have hb1 := boundedBPoly_mulMonB hd (m₀ := 64) (by decide) (-1) hbs
  have hb2 := boundedBPoly_mulMonB hd (m₀ := 134217728) (by decide) (-1) hbs
  have hb3 := boundedBPoly_mulMonB hd (m₀ := 68719476736) (by decide) (-2) hbs
  have hb01 := boundedBPoly_addBPolyF hb0 hb1
  have hb23 := boundedBPoly_addBPolyF hb2 hb3
  refine ⟨boundedBPoly_addBPolyF hb01 hb23, ?_⟩
  unfold mulS2p02cB
  rw [evalBPoly_addBPolyF v (hb01.1.trans hb23.1.symm), evalBPoly_addBPolyF v (hb0.1.trans hb1.1.symm),
      evalBPoly_addBPolyF v (hb2.1.trans hb3.1.symm),
      evalBPoly_mulMonB v hd (by decide) (-1) hbs, evalBPoly_mulMonB v hd (by decide) (-1) hbs,
      evalBPoly_mulMonB v hd (by decide) (-2) hbs]
  have h2 : evalMonom v 64 = v 2 := by simp [evalMonom, evalMonomAux]
  have h9 : evalMonom v 134217728 = v 9 := by simp [evalMonom, evalMonomAux]
  have h12 : evalMonom v 68719476736 = v 12 := by simp [evalMonom, evalMonomAux]
  rw [h2, h9, h12]; push_cast; ring

lemma certS_fCompactB_spec (v : ℕ → ℝ) :
    BoundedBPoly 5 certS_fCompactB ∧
    evalBPoly v certS_fCompactB =
      (1 - v 3 - v 7 - v 10 - v 12 - v 14) *
      (1 - v 4 - v 8 - v 11 - v 13 - v 14) *
      (1 - v 2 - v 6 - v 9 - 2 * v 12) *
      ((1 - v 0 - 4 * v 5) * (1 - v 1 - v 5 - 3 * v 9) * 120 +
       (1 - v 1 - v 5 - 3 * v 9) * (-600) + (-1200) * v 5) +
      (1 - v 3 - v 10 - v 12 - v 14) *
      (1 - v 4 - v 11 - v 13 - v 14) *
      (1 - v 2 - v 9 - 2 * v 12) *
      (1 - v 1 - 3 * v 9) * 600 +
      (1 - v 4 - v 8 - v 11 - v 13 - v 14) * (1800 * (v 5 * v 12)) +
      (-48 + 200 * v 0 - 25 * (v 0) ^ 2 - 100 * (v 0 * v 1) + 3600 * (v 5 * v 12 * v 13)) := by
  have hb_mono : ∀ {d₁ d₂ : ℕ} {B : BPoly}, d₁ ≤ d₂ → BoundedBPoly d₁ B → BoundedBPoly d₂ B :=
    fun hd hB => ⟨hB.1, fun p hp t ht => ⟨(hB.2 p hp t ht).1, le_trans (hB.2 p hp t ht).2 hd⟩⟩
  have h_addLB : ∀ {d : ℕ} (xs : List BPoly), (∀ B ∈ xs, BoundedBPoly d B) →
      BoundedBPoly d (addLB xs) ∧ evalBPoly v (addLB xs) = (xs.map (evalBPoly v)).sum := by
    intro d xs hxs
    have go : ∀ (ys : List BPoly) (acc : BPoly), (∀ B ∈ ys, BoundedBPoly d B) → BoundedBPoly d acc →
        BoundedBPoly d (ys.foldl addBPolyF acc) ∧
        evalBPoly v (ys.foldl addBPolyF acc) = evalBPoly v acc + (ys.map (evalBPoly v)).sum := by
      intro ys; induction ys with
      | nil => intro acc _ hacc; exact ⟨hacc, by simp⟩
      | cons B r ih =>
        intro acc hys hacc
        have hB := hys B (List.mem_cons_self ..)
        obtain ⟨hb, he⟩ := ih (addBPolyF acc B) (fun u hu => hys u (List.mem_cons_of_mem _ hu))
          (boundedBPoly_addBPolyF hacc hB)
        refine ⟨hb, ?_⟩; simp only [List.foldl_cons, List.map_cons, List.sum_cons, he,
          evalBPoly_addBPolyF v (hacc.1.trans hB.1.symm)]; ring
    obtain ⟨hb, he⟩ := go xs emptyBPoly hxs (boundedBPoly_empty d)
    exact ⟨hb, by simpa [addLB, evalBPoly_empty] using he⟩
  -- Build tCore
  have h120_b : BoundedBPoly 0 (ofSPolyF [(0, 120)]) := boundedBPoly_ofSPolyF (boundedPoly_of_check (by decide))
  obtain ⟨h1a_b, h1a_e⟩ := mulS1cB_spec v (by omega) h120_b
  obtain ⟨h1b_b, h1b_e⟩ := mulS0cB_spec v (by omega) h1a_b
  have hm600_b : BoundedBPoly 0 (ofSPolyF [(0, -600)]) := boundedBPoly_ofSPolyF (boundedPoly_of_check (by decide))
  obtain ⟨h2a_b, h2a_e⟩ := mulS1cB_spec v (by omega) hm600_b
  have h3a_b : BoundedBPoly 2 (ofSPolyF [(32768, -1200)]) := boundedBPoly_ofSPolyF (boundedPoly_of_check (by decide))
  obtain ⟨hin_b, hin_e⟩ := h_addLB [mulS0cB (mulS1cB (ofSPolyF [(0, 120)])), mulS1cB (ofSPolyF [(0, -600)]), ofSPolyF [(32768, -1200)]] (by
    intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl; exact h1b_b; exact hb_mono (by omega) h2a_b; exact h3a_b)
  obtain ⟨hs2c_b, hs2c_e⟩ := mul5B_spec v (by omega) 0 64 262144 134217728 68719476736
    (by decide) (by decide) (by decide) (by decide) (by decide) 1 (-1) (-1) (-1) (-2) hin_b
  obtain ⟨hs4_b, hs4_e⟩ := mulSiB_spec v (by omega) 4096 16777216 8589934592 549755813888 4398046511104
    (by decide) (by decide) (by decide) (by decide) (by decide) hs2c_b
  obtain ⟨hs3_b, hs3_e⟩ := mulSiB_spec v (by omega) 512 2097152 1073741824 68719476736 4398046511104
    (by decide) (by decide) (by decide) (by decide) (by decide) hs4_b
  -- Build tP1
  have h600_b : BoundedBPoly 0 (ofSPolyF [(0, 600)]) := boundedBPoly_ofSPolyF (boundedPoly_of_check (by decide))
  obtain ⟨hp1_b, hp1_e⟩ := mulS1p01cB_spec v (by omega) h600_b
  obtain ⟨hp2_b, hp2_e⟩ := mulS2p02cB_spec v (by omega) hp1_b
  obtain ⟨hp4_b, hp4_e⟩ := mul5B_spec v (by omega) 0 4096 8589934592 549755813888 4398046511104
    (by decide) (by decide) (by decide) (by decide) (by decide) 1 (-1) (-1) (-1) (-1) hp2_b
  obtain ⟨hp3_b, hp3_e⟩ := mul5B_spec v (by omega) 0 512 1073741824 68719476736 4398046511104
    (by decide) (by decide) (by decide) (by decide) (by decide) 1 (-1) (-1) (-1) (-1) hp4_b
  -- Build tMatch and tRest
  have hm0_b : BoundedBPoly 2 (ofSPolyF [(68719509504, 1800)]) := boundedBPoly_ofSPolyF (boundedPoly_of_check (by decide))
  obtain ⟨hmt_b, hmt_e⟩ := mulSiB_spec v (by omega) 4096 16777216 8589934592 549755813888 4398046511104
    (by decide) (by decide) (by decide) (by decide) (by decide) hm0_b
  have hr_b : BoundedBPoly 5 (ofSPolyF [(0, -48), (1, 200), (2, -25), (9, -100), (618475323392, 3600)]) :=
    boundedBPoly_ofSPolyF (boundedPoly_of_check (by decide))
  obtain ⟨hall_b, hall_e⟩ := h_addLB (d := 5) [
    mulS3B (mulS4B (mulS2cB (addLB [mulS0cB (mulS1cB (ofSPolyF [(0, 120)])), mulS1cB (ofSPolyF [(0, -600)]), ofSPolyF [(32768, -1200)]]))),
    mulS3p03B (mulS4p04B (mulS2p02cB (mulS1p01cB (ofSPolyF [(0, 600)])))),
    mulS4B (ofSPolyF [(68719509504, 1800)]),
    ofSPolyF [(0, -48), (1, 200), (2, -25), (9, -100), (618475323392, 3600)]] (by
    intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact hs3_b
    · exact hb_mono (by omega) hp3_b
    · exact hb_mono (by omega) hmt_b
    · exact hr_b)
  unfold certS_fCompactB; dsimp only
  refine ⟨hall_b, ?_⟩
  rw [hall_e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold mulS3B mulS4B mulS2cB mulS3p03B mulS4p04B
  have hS3 : evalPoly v [(0, 1), (512, -1), (2097152, -1), (1073741824, -1), (68719476736, -1), (4398046511104, -1)] =
      1 - v 3 - v 7 - v 10 - v 12 - v 14 := by simp [evalPoly, evalMonom, evalMonomAux]; ring
  have hS4 : evalPoly v [(0, 1), (4096, -1), (16777216, -1), (8589934592, -1), (549755813888, -1), (4398046511104, -1)] =
      1 - v 4 - v 8 - v 11 - v 13 - v 14 := by simp [evalPoly, evalMonom, evalMonomAux]; ring
  have hS2c : evalPoly v [(0, 1), (64, -1), (262144, -1), (134217728, -1), (68719476736, -2)] =
      1 - v 2 - v 6 - v 9 - 2 * v 12 := by simp [evalPoly, evalMonom, evalMonomAux]; ring
  have hS3p : evalPoly v [(0, 1), (512, -1), (1073741824, -1), (68719476736, -1), (4398046511104, -1)] =
      1 - v 3 - v 10 - v 12 - v 14 := by simp [evalPoly, evalMonom, evalMonomAux]; ring
  have hS4p : evalPoly v [(0, 1), (4096, -1), (8589934592, -1), (549755813888, -1), (4398046511104, -1)] =
      1 - v 4 - v 11 - v 13 - v 14 := by simp [evalPoly, evalMonom, evalMonomAux]; ring
  have h120 : evalBPoly v (ofSPolyF [(0, 120)]) = 120 := by simp [evalBPoly_ofSPolyF, evalPoly, evalMonom, evalMonomAux]
  have hm600 : evalBPoly v (ofSPolyF [(0, -600)]) = -600 := by simp [evalBPoly_ofSPolyF, evalPoly, evalMonom, evalMonomAux]
  have h600 : evalBPoly v (ofSPolyF [(0, 600)]) = 600 := by simp [evalBPoly_ofSPolyF, evalPoly, evalMonom, evalMonomAux]
  have hx1200 : evalBPoly v (ofSPolyF [(32768, -1200)]) = -1200 * v 5 := by simp [evalBPoly_ofSPolyF, evalPoly, evalMonom, evalMonomAux]
  have hmt : evalBPoly v (ofSPolyF [(68719509504, 1800)]) = 1800 * (v 5 * v 12) := by
    simp [evalBPoly_ofSPolyF, evalPoly, evalMonom, evalMonomAux]
  have hr : evalBPoly v (ofSPolyF [(0, -48), (1, 200), (2, -25), (9, -100), (618475323392, 3600)]) =
      -48 + 200 * v 0 - 25 * (v 0) ^ 2 - 100 * (v 0 * v 1) + 3600 * (v 5 * v 12 * v 13) := by
    simp [evalBPoly_ofSPolyF, evalPoly, evalMonom, evalMonomAux]; ring
  rw [hs3_e, hs4_e, hs2c_e, hin_e, hp3_e, hp4_e, hp2_e, hp1_e, hmt_e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h1b_e, h1a_e, h2a_e,
    hS3, hS4, hS2c, hS3p, hS4p, h120, hm600, h600, hx1200, hmt, hr, mul_assoc, add_assoc]

def certS_fOrb : SPoly := [
  (0, 72), (4096, -400), (4608, 1100), (4672, -1200), (4680, 600), (4681, -120),
  (8192, -25), (37440, 1200), (70208, -1200), (16781896, -2400), (134222336, -3600), (134484480, 7200),
  (134517248, -2400), (136318976, -1800), (268440064, 3600), (268702208, -7200), (272633856, -1800), (285217280, -7200),
  (1090523712, -7200), (1210322944, -3600), (8589939264, 7200), (8589972032, -7200), (8606716480, -3600), (68719480832, 3600),
  (68855795712, 21600), (69793222656, -14400), (69795319808, 7200), (69927440384, 4800), (69929537536, -14400), (69944217600, -4800),
  (77309411328, 1800), (77309415936, 7200), (77462503424, -2880), (137438957568, -3600), (137438990336, 3600), (137575272448, -7200),
  (138512699392, 14400), (138512732160, -14400), (138514796544, -7200), (146028892160, 7200), (146028924928, -7200), (146030989312, -14400),
  (146045669376, -3600), (154618822656, 1800), (549755818496, -7200), (549755851264, 7200), (549890036224, 14400), (549890068992, -14400),
  (549890298368, -7200), (550829822464, -14400), (550831656960, 14400), (558345753088, 7200), (558346015232, -14400), (558347850240, -7200),
  (558362530304, -2400), (619551133696, -7200), (628138967040, 3600), (4398046511104, -1200), (4398046515200, 2400), (4398180732928, -7200),
  (4466765991936, -7200), (4466766024704, 7200), (4466900209664, 14400), (4466900242432, -14400), (4467839733760, 7200), (4467839995904, -14400),
  (4467841830912, -2400), (4475355922432, -21600), (4475356188672, -14400), (4947802324992, 7200), (4947802329088, -3600), (4947802357760, -7200),
  (4947802361856, 3600), (4947938639872, 28800), (4947938643968, -7200), (4948876070912, 14400), (4948878168064, -7200), (4949027061760, -14400),
  (4956392259584, -7200), (4956392263680, 2400), (4956394356736, 28800), (4956394360832, -7200), (4956409036800, 2400), (4956409040896, -600),
  (5016521801728, -2400), (5016521834496, 2400), (5017612320768, -14400), (5025111736320, 14400), (5025111769088, -14400), (5025128513536, -7200),
  (8796093022208, 1200), (8796227239936, -3600), (8796227502080, 7200), (8796227534848, -2400), (8796378234880, -7200), (8873402433536, 7200),
  (9345848836096, -7200), (9345848868864, 7200), (9345983053824, 14400), (9345983086592, -14400), (9345983315968, -7200), (9346922840064, -14400),
  (9354438770688, 7200), (9354439032832, -14400), (9354440867840, -7200), (9354455547904, -2400)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem certS_fCompact_canon : canonBPolyWL certS_fCompactB = certS_fOrb := rfl

lemma avgOrbitPoly_certS_fOrb (v : ℕ → ℝ) :
    avgOrbitPoly certS_fOrb v = avgOrbitBPoly certS_fCompactB v := by
  rw [← certS_fCompact_canon]
  exact avgOrbitBPoly_canonBPolyWL v (by omega) (certS_fCompactB_spec v).1.2

end CompactFOrb

end BipartiteChoice
