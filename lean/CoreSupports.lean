import IsolatedExtension
namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
set_option autoImplicit false
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

def colorSupport (F : ι → Finset α) (x : α) : Finset ι :=
  univ.filter (fun i => x∈F i)

theorem mem_colorSupport (F : ι → Finset α) (x : α) (i : ι) :
    i∈colorSupport F x ↔ x∈F i := by simp [colorSupport]

def supportFamily (F : ι → Finset α) (i : ι) : Finset (Finset ι) :=
  (F i).image (colorSupport F)

theorem mem_supportFamily (F : ι → Finset α) (i : ι) (S : Finset ι) :
    S∈supportFamily F i ↔ i∈S ∧ S∈(palette F).image (colorSupport F) := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨(mem_colorSupport F x i).2 hx,mem_image.mpr ⟨x,(mem_palette F).2 ⟨i,hx⟩,rfl⟩⟩
  · rintro ⟨hi,h⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨x,(mem_colorSupport F x i).1 hi,rfl⟩

theorem support_inj_on_minHit (F : ι → Finset α) (T : Finset α)
    (ht : MinHit F T) {x y : α} (hx : x∈T) (hy : y∈T)
    (he : colorSupport F x=colorSupport F y) : x=y := by
  obtain ⟨i,hi⟩ := (private_iff _ _).mp ht |>.2 x hx
  have H := (mem_colorSupport F x i).2 hi.1
  rw [he] at H
  exact (hi.2 y hy ((mem_colorSupport F y i).1 H)).symm

theorem minHit_support_image (F : ι → Finset α) (T : Finset α)
    (ht : MinHit F T) :
    MinHit (supportFamily F) (T.image (colorSupport F)) := by
  obtain ⟨hits,priv⟩ := (private_iff _ _).mp ht
  apply (private_iff _ _).mpr
  constructor
  · intro i
    obtain ⟨x,hx,hi⟩ := hits i
    exact ⟨_,mem_image_of_mem _ hx,mem_image_of_mem _ hi⟩
  · intro S hS
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
    obtain ⟨i,hi⟩ := priv x hx
    refine ⟨i,mem_image_of_mem _ hi.1,?_⟩
    intro S hS hSi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hS
    have H := (mem_supportFamily F i _).1 hSi |>.1
    have E := hi.2 y hy ((mem_colorSupport F y i).1 H)
    rw [E]

theorem card_minHit_support_image (F : ι → Finset α) (T : Finset α)
    (ht : MinHit F T) : (T.image (colorSupport F)).card=T.card :=
  card_image_of_injOn (fun _ hx _ hy he => support_inj_on_minHit F T ht hx hy he)

def supportClass (F : ι → Finset α) (S : Finset ι) : Finset α :=
  (palette F).filter (fun x => colorSupport F x=S)

theorem supportClass_disjoint (F : ι → Finset α) :
    Pairwise fun P Q => Disjoint (supportClass F P) (supportClass F Q) := by
  intro P Q ne
  exact disjoint_left.mpr fun x hx hy =>
    ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

theorem minHit_from_representatives (F : ι → Finset α) (T : Finset α)
    (hS : MinHit (supportFamily F) (T.image (colorSupport F)))
    (hinj : ∀ x∈T,∀ y∈T,colorSupport F x=colorSupport F y → x=y) : MinHit F T := by
  obtain ⟨hits,priv⟩ := (private_iff _ _).mp hS
  apply (private_iff _ _).mpr
  constructor
  · intro i
    obtain ⟨S,hS,hSi⟩ := hits i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
    exact ⟨x,hx,(mem_colorSupport F x i).1 ((mem_supportFamily F i _).1 hSi).1⟩
  · intro x hx
    obtain ⟨i,hi⟩ := priv _ (mem_image_of_mem _ hx)
    refine ⟨i,(mem_colorSupport F x i).1 ((mem_supportFamily F i _).1 hi.1).1,?_⟩
    intro y hy hyi
    exact hinj y hy x hx (hi.2 _ (mem_image_of_mem _ hy) (mem_image_of_mem _ hyi))

#print axioms minHit_support_image
#print axioms minHit_from_representatives
end XILONAI.WeightedExtension
