import Mathlib

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace QuaternionEntropy

variable {E Ω Δ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace Ω] [MeasurableSpace Δ]
variable {μ : Measure Ω} {ν : Measure Δ} (u : Ω → E) (v : Δ → E)
variable (A : E →L[ℝ] Lp ℝ 2 μ) (D : E →L[ℝ] Lp ℝ 2 ν)
variable (hA : ∀ y, (A y:Ω→ℝ)=ᵐ[μ] fun a=>⟪u a,y⟫)
variable (hD : ∀ y, (D y:Δ→ℝ)=ᵐ[ν] fun b=>⟪v b,y⟫)

include hA in
lemma adjoint_indicator (S : Set Ω) (hS : MeasurableSet S) (hSm : μ S≠∞) (y : E) :
    ⟪A.adjoint (indicatorConstLp 2 hS hSm (1:ℝ)),y⟫ = ∫ a in S,⟪u a,y⟫ ∂μ := by
  rw [A.adjoint_inner_left,L2.inner_indicatorConstLp_one]
  exact integral_congr_ae ((hA y).filter_mono (ae_mono Measure.restrict_le_self))

include hA hD in
lemma indicator_overlap (c : ℝ) (hc : ∀ a b, |⟪u a,v b⟫|≤c)
    (S : Set Ω) (T : Set Δ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSm : μ S≠∞) (hTm : ν T≠∞) :
    |⟪A.adjoint (indicatorConstLp 2 hS hSm (1:ℝ)),
          D.adjoint (indicatorConstLp 2 hT hTm (1:ℝ))⟫| ≤ μ.real S * ν.real T * c := by
  let aS := A.adjoint (indicatorConstLp 2 hS hSm (1:ℝ))
  let bT := D.adjoint (indicatorConstLp 2 hT hTm (1:ℝ))
  have hTfin : IsFiniteMeasure (ν.restrict T) := ⟨by simpa [Measure.restrict_apply_univ] using hTm.lt_top⟩
  have hSfin : IsFiniteMeasure (μ.restrict S) := ⟨by simpa [Measure.restrict_apply_univ] using hSm.lt_top⟩
  have h1 (a : Ω) : |⟪u a,bT⟫| ≤ ν.real T*c := by
    rw [real_inner_comm,show ⟪bT,u a⟫=∫ b in T,⟪v b,u a⟫ ∂ν from adjoint_indicator v D hD T hT hTm (u a)]
    have hh : ‖∫ b in T,⟪v b,u a⟫ ∂ν‖ ≤ c * (ν.restrict T).real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards with b
      rw [real_inner_comm,Real.norm_eq_abs]
      exact hc a b
    simpa [Real.norm_eq_abs,Measure.real,Measure.restrict_apply_univ,mul_comm] using hh
  change |⟪aS,bT⟫|≤_
  rw [show ⟪aS,bT⟫=∫ a in S,⟪u a,bT⟫ ∂μ from adjoint_indicator u A hA S hS hSm bT]
  have hh : ‖∫ a in S,⟪u a,bT⟫ ∂μ‖ ≤ (ν.real T*c) * (μ.restrict S).real Set.univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with a
    rw [Real.norm_eq_abs]
    exact h1 a
  simpa [Real.norm_eq_abs,Measure.real,Measure.restrict_apply_univ,mul_comm,mul_left_comm,mul_assoc] using hh

end QuaternionEntropy

open scoped RealInnerProductSpace
namespace QuaternionEntropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def complexPair (x y u v : E) : ℂ :=
  ⟨⟪x,u⟫-⟪y,v⟫,⟪x,v⟫+⟪y,u⟫⟩

lemma pair_norm_le (x y u v : E) :
    ‖complexPair x y u v‖ ≤ Real.sqrt (‖x‖^2+‖y‖^2)*Real.sqrt (‖u‖^2+‖v‖^2) := by
  let z := complexPair x y u v
  by_cases hz:z=0
  · change ‖z‖≤_
    rw [hz,norm_zero]
    positivity
  let a := z.re/‖z‖
  let b := z.im/‖z‖
  have hn : 0<‖z‖ := norm_pos_iff.mpr hz
  have hab : a^2+b^2=1 := by
    dsimp [a,b]
    rw [div_pow,div_pow,←add_div,pow_two z.re,pow_two z.im,←Complex.normSq_apply,←Complex.sq_norm]
    exact div_self (by positivity)
  let U := a • u+b • v
  let V := b • u-a • v
  have hrot : ‖U‖^2+‖V‖^2=‖u‖^2+‖v‖^2 := by
    dsimp [U,V]
    rw [norm_add_sq_real,norm_sub_sq_real]
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_left,inner_smul_right,RCLike.conj_to_real]
    have h := congrArg (fun r:ℝ=>r*(‖u‖^2+‖v‖^2)) hab
    nlinarith
  have he : ‖z‖=⟪x,U⟫+⟪y,V⟫ := by
    have hsum : (z.re^2+z.im^2)/‖z‖=‖z‖ := by
      rw [pow_two z.re,pow_two z.im,←Complex.normSq_apply,←Complex.sq_norm]
      field_simp
    dsimp [U,V,a,b]
    simp only [inner_add_right,inner_sub_right,inner_smul_right ]
    calc
      _ = (z.re^2+z.im^2)/‖z‖ := hsum.symm
      _ = _ := by dsimp [z,complexPair]; ring
  have hcs : ‖z‖ ≤ ‖x‖*‖U‖+‖y‖*‖V‖ := by
    rw [he]
    exact add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
  have h2 : (‖x‖*‖U‖+‖y‖*‖V‖)^2 ≤ (‖x‖^2+‖y‖^2)*(‖u‖^2+‖v‖^2) := by
    rw [←hrot]
    nlinarith [sq_nonneg (‖x‖*‖V‖-‖y‖*‖U‖)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hcs).trans h2

end QuaternionEntropy

open Finset Set Complex.HadamardThreeLines
open scoped BigOperators

namespace QuaternionEntropy

noncomputable def stripSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → κ → ℂ) (a : ι → ℝ) (b : κ → ℝ) (z : ℂ) : ℂ :=
  ∑ i, ∑ j, M i j * Complex.exp (((Real.log (a i)+Real.log (b j):ℝ):ℂ)*z)

lemma stripSum_factor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → κ → ℂ) (a : ι → ℝ) (b : κ → ℝ) (z : ℂ) :
    stripSum M a b z =
      ∑ i,∑ j,M i j*(Complex.exp ((Real.log (a i):ℂ)*z)*Complex.exp ((Real.log (b j):ℂ)*z)) := by
  unfold stripSum
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [←Complex.exp_add,Complex.ofReal_add,add_mul]

lemma stripSum_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → κ → ℂ) (a : ι → ℝ) (b : κ → ℝ) :
    BddAbove ((norm ∘ stripSum M a b) '' verticalClosedStrip 0 1) := by
  refine ⟨∑ i,∑ j,‖M i j‖*Real.exp |Real.log (a i)+Real.log (b j)|,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  apply norm_sum_le_of_le
  intro i _
  apply norm_sum_le_of_le
  intro j _
  rw [norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) hz.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) hz.2)

lemma finite_interp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → κ → ℂ) (a : ι → ℝ) (b : κ → ℝ) (c t : ℝ)
    (ha : ∀ i,0<a i) (hb : ∀ j,0<b j) (ht : t∈Icc (0:ℝ) 1)
    (hleft : ∀ (X : ι → ℂ) (Y : κ → ℂ), (∀ i,‖X i‖=1) → (∀ j,‖Y j‖=1) →
      ‖∑ i,∑ j,M i j*(X i*Y j)‖ ≤ 1)
    (hright : ∑ i,∑ j,‖M i j‖*a i*b j ≤ c) :
    ‖stripSum M a b (t:ℂ)‖ ≤ c^t := by
  have hdiff : Differentiable ℂ (stripSum M a b) := by
    unfold stripSum
    fun_prop
  have h0 (z : ℂ) (hz : z.re=0) : ‖stripSum M a b z‖≤1 := by
    rw [stripSum_factor]
    apply hleft
    · intro i
      simp [Complex.norm_exp,hz]
    · intro j
      simp [Complex.norm_exp,hz]
  have h1 (z : ℂ) (hz : z.re=1) : ‖stripSum M a b z‖≤c := by
    apply le_trans _ hright
    unfold stripSum
    apply norm_sum_le_of_le
    intro i _
    apply norm_sum_le_of_le
    intro j _
    rw [norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,hz,mul_one,Real.exp_add,Real.exp_log (ha i),Real.exp_log (hb j)]
    ring_nf
    rfl
  have hz : (t:ℂ)∈verticalClosedStrip 0 1 := by exact ⟨by simpa using ht.1, by simpa using ht.2⟩
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' (stripSum M a b) hz hdiff.diffContOnCl
    (stripSum_bound M a b) (a:=1) (b:=c) h0 h1
  simpa using h

end QuaternionEntropy

open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace BigOperators
namespace QuaternionEntropy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (S : ι → Set Ω) (hS : ∀ i,MeasurableSet (S i)) (hSm : ∀ i,μ (S i)≠∞)

noncomputable def indic (i : ι) : Lp ℝ 2 μ := indicatorConstLp 2 (hS i) (hSm i) 1

lemma indic_inner (hdis : ∀ i j, i≠j → Disjoint (S i) (S j)) (i j : ι) :
    ⟪indic S hS hSm i,indic S hS hSm j⟫ = if i=j then μ.real (S i) else 0 := by
  unfold indic
  rw [L2.inner_indicatorConstLp_indicatorConstLp (hS i) (hS j) (hSm i) (hSm j)]
  by_cases hij : i=j
  · subst j
    simp
  · simp [hij,Set.disjoint_iff_inter_eq_empty.mp (hdis i j hij)]

noncomputable def indicSum (a : ι → ℝ) : Lp ℝ 2 μ :=
  ∑ i,a i • indic S hS hSm i

lemma indicSum_norm_sq (hdis : ∀ i j,i≠j → Disjoint (S i) (S j)) (a : ι → ℝ) :
    ‖indicSum S hS hSm a‖^2 = ∑ i,(a i)^2*μ.real (S i) := by
  rw [←real_inner_self_eq_norm_sq]
  unfold indicSum
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,RCLike.conj_to_real,
    indic_inner S hS hSm hdis,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma two_parts_norm (hdis : ∀ i j,i≠j → Disjoint (S i) (S j)) (a : ι → ℝ) (X : ι → ℂ)
    (hX : ∀ i,‖X i‖=1) :
    ‖indicSum S hS hSm (fun i=>a i*(X i).re)‖^2+
    ‖indicSum S hS hSm (fun i=>a i*(X i).im)‖^2=∑ i,(a i)^2*μ.real (S i) := by
  rw [indicSum_norm_sq S hS hSm hdis,indicSum_norm_sq S hS hSm hdis,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := Complex.sq_norm (X i)
  rw [hX i,one_pow,Complex.normSq_apply] at h
  linear_combination -(a i)^2*μ.real (S i)*h

end QuaternionEntropy

open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace BigOperators
namespace QuaternionEntropy

variable {Ω Δ E ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {μ : Measure Ω} {ν : Measure Δ}
variable (S : ι → Set Ω) (T : κ → Set Δ)
variable (hS : ∀ i,MeasurableSet (S i)) (hT : ∀ j,MeasurableSet (T j))
variable (hSm : ∀ i,μ (S i)≠∞) (hTm : ∀ j,ν (T j)≠∞)
variable (A : E →L[ℝ] Lp ℝ 2 μ) (D : E →L[ℝ] Lp ℝ 2 ν)

noncomputable def crossArray (a : ι → ℝ) (b : κ → ℝ) : ι → κ → ℂ :=
  fun i j=> ((a i*b j*⟪A.adjoint (indic S hS hSm i),D.adjoint (indic T hT hTm j)⟫:ℝ):ℂ)

lemma complex_phase_pair (a : ι → ℝ) (b : κ → ℝ) (X : ι → ℂ) (Y : κ → ℂ) :
  (∑ i,∑ j,crossArray S T hS hT hSm hTm A D a b i j*(X i*Y j)) =
    complexPair
      (A.adjoint (indicSum S hS hSm (fun i=>a i*(X i).re)))
      (A.adjoint (indicSum S hS hSm (fun i=>a i*(X i).im)))
      (D.adjoint (indicSum T hT hTm (fun j=>b j*(Y j).re)))
      (D.adjoint (indicSum T hT hTm (fun j=>b j*(Y j).im))) := by
  apply Complex.ext
  · simp only [crossArray,complexPair,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,indicSum,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,RCLike.conj_to_real]
    rw [←Finset.sum_sub_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [crossArray,complexPair,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,indicSum,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,RCLike.conj_to_real]
    rw [←Finset.sum_add_distrib, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

lemma simple_left_endpoint (hA : ‖A‖≤1) (hD : ‖D‖≤1)
    (hSd : ∀ i j,i≠j → Disjoint (S i) (S j))
    (hTd : ∀ i j,i≠j → Disjoint (T i) (T j))
    (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∑ i,(a i)^2*μ.real (S i) ≤ 1) (hb : ∑ j,(b j)^2*ν.real (T j) ≤ 1)
    (X : ι → ℂ) (Y : κ → ℂ) (hX : ∀ i,‖X i‖=1) (hY : ∀ j,‖Y j‖=1) :
    ‖∑ i,∑ j,crossArray S T hS hT hSm hTm A D a b i j*(X i*Y j)‖ ≤ 1 := by
  rw [complex_phase_pair]
  apply (pair_norm_le _ _ _ _).trans
  have hnA (f : Lp ℝ 2 μ) : ‖A.adjoint f‖≤‖f‖ := calc
    _ ≤ ‖A.adjoint‖*‖f‖ := A.adjoint.le_opNorm _
    _ ≤ 1*‖f‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    _ = _ := one_mul _
  have hnD (f : Lp ℝ 2 ν) : ‖D.adjoint f‖≤‖f‖ := calc
    _ ≤ ‖D.adjoint‖*‖f‖ := D.adjoint.le_opNorm _
    _ ≤ 1*‖f‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
    _ = _ := one_mul _
  have hx := two_parts_norm S hS hSm hSd a X hX
  have hy := two_parts_norm T hT hTm hTd b Y hY
  have left : Real.sqrt (‖A.adjoint (indicSum S hS hSm (fun i=>a i*(X i).re))‖^2+
      ‖A.adjoint (indicSum S hS hSm (fun i=>a i*(X i).im))‖^2)≤1 := by
    apply Real.sqrt_le_one.mpr
    have hp := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hnA (indicSum S hS hSm (fun i=>a i*(X i).re)))
    have hq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hnA (indicSum S hS hSm (fun i=>a i*(X i).im)))
    linarith
  have right : Real.sqrt (‖D.adjoint (indicSum T hT hTm (fun j=>b j*(Y j).re))‖^2+
      ‖D.adjoint (indicSum T hT hTm (fun j=>b j*(Y j).im))‖^2)≤1 := by
    apply Real.sqrt_le_one.mpr
    have hp := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hnD (indicSum T hT hTm (fun j=>b j*(Y j).re)))
    have hq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hnD (indicSum T hT hTm (fun j=>b j*(Y j).im)))
    linarith
  calc
    _ ≤ 1*1 := mul_le_mul left right (Real.sqrt_nonneg _) (by norm_num)
    _ = 1 := one_mul _

lemma simple_right_endpoint (u : Ω → E) (v : Δ → E)
    (hA : ∀ y, (A y:Ω→ℝ)=ᵐ[μ] fun a=>⟪u a,y⟫)
    (hD : ∀ y, (D y:Δ→ℝ)=ᵐ[ν] fun b=>⟪v b,y⟫)
    (c : ℝ) (hc : 0≤c) (hover : ∀ x y, |⟪u x,v y⟫|≤c)
    (a : ι → ℝ) (b : κ → ℝ) (ha0 : ∀ i,0≤a i) (hb0 : ∀ j,0≤b j)
    (ha : ∑ i,(a i)^2*μ.real (S i) ≤ 1) (hb : ∑ j,(b j)^2*ν.real (T j) ≤ 1) :
    ∑ i,∑ j,‖crossArray S T hS hT hSm hTm A D a b i j‖*a i*b j≤c := by
  have hh (i : ι) (j : κ) :
      ‖crossArray S T hS hT hSm hTm A D a b i j‖*a i*b j
      ≤ ((a i)^2*μ.real (S i))*((b j)^2*ν.real (T j))*c := by
    have h := indicator_overlap u v A D hA hD c hover (S i) (T j) (hS i) (hT j) (hSm i) (hTm j)
    unfold crossArray indic at *
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (ha0 i),abs_of_nonneg (hb0 j)]
    calc
      _ ≤ (a i*b j*(μ.real (S i)*ν.real (T j)*c))*a i*b j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h (mul_nonneg (ha0 i) (hb0 j))) (ha0 i)) (hb0 j)
      _ = _ := by ring
  calc
    _ ≤ ∑ i,∑ j,((a i)^2*μ.real (S i))*((b j)^2*ν.real (T j))*c :=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hh i j))
    _ = (∑ i,(a i)^2*μ.real (S i))*(∑ j,(b j)^2*ν.real (T j))*c := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ 1*1*c := mul_le_mul_of_nonneg_right (mul_le_mul ha hb (by positivity) (by norm_num)) hc
    _ = c := by ring

lemma simple_interpolation (u : Ω → E) (v : Δ → E)
    (hAf : ∀ y, (A y:Ω→ℝ)=ᵐ[μ] fun a=>⟪u a,y⟫)
    (hDf : ∀ y, (D y:Δ→ℝ)=ᵐ[ν] fun b=>⟪v b,y⟫)
    (hA : ‖A‖≤1) (hD : ‖D‖≤1)
    (hSd : ∀ i j,i≠j → Disjoint (S i) (S j))
    (hTd : ∀ i j,i≠j → Disjoint (T i) (T j))
    (a : ι → ℝ) (b : κ → ℝ)
    (ha0 : ∀ i,0<a i) (hb0 : ∀ j,0<b j)
    (ha : ∑ i,(a i)^2*μ.real (S i) ≤ 1) (hb : ∑ j,(b j)^2*ν.real (T j) ≤ 1)
    (c t : ℝ) (hc : 0≤c) (hover : ∀ x y, |⟪u x,v y⟫|≤c) (ht : t∈Set.Icc (0:ℝ) 1) :
    ‖stripSum (crossArray S T hS hT hSm hTm A D a b) a b (t:ℂ)‖≤c^t := by
  apply finite_interp _ _ _ _ _ ha0 hb0 ht
  · exact simple_left_endpoint S T hS hT hSm hTm A D hA hD hSd hTd a b ha hb
  · exact simple_right_endpoint S T hS hT hSm hTm A D u v hAf hDf c hc hover a b
      (fun i=>(ha0 i).le) (fun j=>(hb0 j).le) ha hb

lemma strip_real_pair (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i,0<a i) (hb : ∀ j,0<b j) (t : ℝ) :
    stripSum (crossArray S T hS hT hSm hTm A D a b) a b (t:ℂ) =
      (⟪A.adjoint (indicSum S hS hSm (fun i=>a i^(1+t))),
        D.adjoint (indicSum T hT hTm (fun j=>b j^(1+t)))⟫:ℝ) := by
  rw [stripSum_factor]
  have hExp (r : ℝ) (hr : 0<r) :
      Complex.exp ((Real.log r:ℂ)*(t:ℂ)) = (r^t:ℝ) := by
    rw [←Complex.ofReal_mul,←Complex.ofReal_exp,Real.rpow_def_of_pos hr]
  simp_rw [hExp _ (ha _),hExp _ (hb _)]
  unfold crossArray indicSum
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,RCLike.conj_to_real]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.rpow_add (ha i),Real.rpow_add (hb j),Real.rpow_one,Real.rpow_one]
    ring
  · simp [Complex.mul_im]

end QuaternionEntropy

open MeasureTheory Filter
open scoped ENNReal Topology
namespace QuaternionEntropy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def posApprox (a : Ω → ℝ) (n : ℕ) : SimpleFunc Ω ℝ :=
  (SimpleFunc.eapprox (fun x=>ENNReal.ofReal (a x)) n).map ENNReal.toReal

lemma posApprox_nonneg (a : Ω → ℝ) (n : ℕ) (x : Ω) : 0≤posApprox a n x :=
  ENNReal.toReal_nonneg

lemma posApprox_le (a : Ω → ℝ) (ha : ∀ x,0≤a x) (hm : Measurable a) (n : ℕ) (x : Ω) :
    posApprox a n x≤a x := by
  have h : SimpleFunc.eapprox (fun x=>ENNReal.ofReal (a x)) n x≤ENNReal.ofReal (a x) := by
    rw [←SimpleFunc.iSup_eapprox_apply hm.ennreal_ofReal x]
    exact le_iSup (fun n=>SimpleFunc.eapprox (fun x=>ENNReal.ofReal (a x)) n x) n
  unfold posApprox
  rw [SimpleFunc.coe_map,Function.comp_apply,←ENNReal.toReal_ofReal (ha x)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

lemma posApprox_tendsto (a : Ω → ℝ) (ha : ∀ x,0≤a x) (hm : Measurable a) (x : Ω) :
    Tendsto (fun n=>posApprox a n x) atTop (𝓝 (a x)) := by
  have h := SimpleFunc.tendsto_eapprox hm.ennreal_ofReal x
  have hh := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  simpa [posApprox,SimpleFunc.coe_map,Function.comp_apply,Function.comp_def,ENNReal.toReal_ofReal (ha x)] using hh

lemma memLp_of_sq_integral (a : Ω → ℝ) (hm : Measurable a)
    (hfin : (∫⁻ x, ENNReal.ofReal ((a x)^2) ∂μ) ≠∞) : MemLp a 2 μ := by
  unfold MemLp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  have h : (∫⁻ x, ‖a x‖ₑ ^ (2:ℝ) ∂μ) = ∫⁻ x, ENNReal.ofReal ((a x)^2) ∂μ := by
    apply lintegral_congr
    intro x
    rw [ENNReal.rpow_two,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]
  rw [h]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin

lemma posApprox_memLp (a : Ω → ℝ) (ha : ∀ x,0≤a x) (hm : Measurable a) (hp : MemLp a 2 μ) (n : ℕ) :
    MemLp (posApprox a n) 2 μ := by
  apply hp.mono' (posApprox a n).measurable.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (posApprox_nonneg a n x)]
  exact posApprox_le a ha hm n x

end QuaternionEntropy

open MeasureTheory Filter
open scoped ENNReal Topology
namespace QuaternionEntropy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma l2_limit_of_order (a : Ω → ℝ) (ha : ∀ x,0≤a x)
    (hfin : (∫⁻ x,ENNReal.ofReal ((a x)^2) ∂μ)≠∞)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n,Measurable (f n)) (hg : Measurable g)
    (hf0 : ∀ n x,0≤f n x) (hfa : ∀ n x,f n x≤a x)
    (hg0 : ∀ x,0≤g x) (hga : ∀ x,g x≤a x)
    (hlim : ∀ x,Tendsto (fun n=>f n x) atTop (𝓝 (g x)))
    (hfLp : ∀ n,MemLp (f n) 2 μ) (hgLp : MemLp g 2 μ) :
    Tendsto (fun n=>(hfLp n).toLp (f n)) atTop (𝓝 (hgLp.toLp g)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hfLp g hgLp).mpr
  have hdom : Tendsto (fun n=>∫⁻ x,ENNReal.ofReal ((f n x-g x)^2) ∂μ) atTop (𝓝 0) := by
    have hh := tendsto_lintegral_of_dominated_convergence (μ:=μ)
      (F:=fun n x=>ENNReal.ofReal ((f n x-g x)^2)) (f:=fun _=>0)
      (fun x=>ENNReal.ofReal ((a x)^2))
      (fun n=>(ENNReal.measurable_ofReal.comp (((hf n).sub hg).pow_const 2))) ?_ hfin ?_
    · simpa using hh
    · intro n
      filter_upwards with x
      apply ENNReal.ofReal_le_ofReal
      have hh : |f n x-g x|≤a x := abs_le.mpr ⟨by linarith [hf0 n x,hga x],by linarith [hg0 x,hfa n x]⟩
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (ha x)).mpr hh
    · filter_upwards with x
      have hh := (hlim x).sub (tendsto_const_nhds (x:=g x))
      have hp := hh.pow 2
      have hh' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp
      simpa [Function.comp_def] using hh'
  have hnorm (n : ℕ) : eLpNorm (f n-g) 2 μ =
      (∫⁻ x,ENNReal.ofReal ((f n x-g x)^2) ∂μ)^(1/2:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) ((hf n).sub hg).aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    congr 1
    apply lintegral_congr
    intro x
    change ‖f n x-g x‖ₑ ^ (2:ℝ)=ENNReal.ofReal ((f n x-g x)^2)
    rw [ENNReal.rpow_two,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]
  simp_rw [hnorm]
  have hh := (ENNReal.continuous_rpow_const (y:=(1/2:ℝ))).continuousAt.tendsto.comp hdom
  simpa [Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))] using hh

end QuaternionEntropy

open MeasureTheory Finset Set
open scoped ENNReal BigOperators
namespace QuaternionEntropy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def posCells (f : SimpleFunc Ω ℝ) := f.range.filter (fun x=>0<x)

noncomputable def cell (f : SimpleFunc Ω ℝ) (i : ↥(posCells f)) : Set Ω :=
  f ⁻¹' {(i:ℝ)}

lemma cell_measurable (f : SimpleFunc Ω ℝ) (i : ↥(posCells f)) : MeasurableSet (cell f i) :=
  f.measurable (measurableSet_singleton _)

lemma cell_pos (f : SimpleFunc Ω ℝ) (i : ↥(posCells f)) : 0<(i:ℝ) :=
  (Finset.mem_filter.mp i.property).2

lemma cell_finite (f : SimpleFunc Ω ℝ) (hf : MemLp f 2 μ) (i : ↥(posCells f)) :
    μ (cell f i)≠∞ := by
  have hfin := f.measure_support_lt_top_of_memLp hf (by norm_num) (by norm_num)
  apply (lt_of_le_of_lt (measure_mono ?_) hfin).ne
  intro x hx
  change f x≠0
  change f x=(i:ℝ) at hx
  rw [hx]
  exact (cell_pos f i).ne'

lemma cell_disjoint (f : SimpleFunc Ω ℝ) (i j : ↥(posCells f)) (hij : i≠j) :
    Disjoint (cell f i) (cell f j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  change f x=(i:ℝ) at hi
  change f x=(j:ℝ) at hj
  exact hij (Subtype.ext (hi.symm.trans hj))

lemma cells_sum_pointwise (f : SimpleFunc Ω ℝ) (hf : ∀ x,0≤f x) (p : ℝ) (hp : 0<p) (x : Ω) :
    ∑ i : ↥(posCells f), (cell f i).indicator (fun _=>(i:ℝ)^p) x = (f x)^p := by
  classical
  by_cases hz : f x=0
  · rw [hz,Real.zero_rpow hp.ne']
    apply Finset.sum_eq_zero
    intro i _
    have hxi : x∉cell f i := by
      intro hx
      change f x=(i:ℝ) at hx
      exact (cell_pos f i).ne' (hx.symm.trans hz)
    rw [Set.indicator_of_notMem hxi]
  · let i : ↥(posCells f) := ⟨f x,Finset.mem_filter.mpr ⟨f.mem_range_self x,lt_of_le_of_ne (hf x) (Ne.symm hz)⟩⟩
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem (show x∈cell f i from rfl)]
    · intro j _ hj
      apply Set.indicator_of_notMem
      intro hx
      exact hj (Subtype.ext (show (j:ℝ)=f x from hx.symm))
    · simp

lemma cell_sum_lp (f : SimpleFunc Ω ℝ) (hf : MemLp f 2 μ) (h0 : ∀ x,0≤f x)
    (p : ℝ) (hp : 0<p) (hfp : MemLp (fun x=>(f x)^p) 2 μ) :
    indicSum (cell f) (cell_measurable f) (cell_finite f hf) (fun i=>(i:ℝ)^p) =
      hfp.toLp (fun x=>(f x)^p) := by
  classical
  apply Lp.ext
  rw [indicSum]
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : ↥(posCells f)=>(i:ℝ)^p • indic (cell f) (cell_measurable f) (cell_finite f hf) i)
  have hh (i : ↥(posCells f)) :
    ((i:ℝ)^p • indic (cell f) (cell_measurable f) (cell_finite f hf) i : Lp ℝ 2 μ) =ᵐ[μ]
      (cell f i).indicator (fun _=>(i:ℝ)^p) := by
    have h1 := Lp.coeFn_smul ((i:ℝ)^p) (indic (cell f) (cell_measurable f) (cell_finite f hf) i)
    have h2 := indicatorConstLp_coeFn (p:=2) (hs:=cell_measurable f i) (hμs:=cell_finite f hf i) (c:=(1:ℝ))
    filter_upwards [h1,h2] with x hx hy
    rw [hx]
    change (i:ℝ)^p * (indic (cell f) (cell_measurable f) (cell_finite f hf) i) x=_
    rw [show (indic (cell f) (cell_measurable f) (cell_finite f hf) i) x=(cell f i).indicator (fun _=>1) x from hy]
    by_cases hz:x∈cell f i <;> simp [hz]
  have hall := ae_all_iff.mpr hh
  filter_upwards [hsum,hall,hfp.coeFn_toLp] with x hx hy hz
  rw [hx,hz]
  change ∑ i : ↥(posCells f), ((i:ℝ)^p • indic (cell f) (cell_measurable f) (cell_finite f hf) i : Lp ℝ 2 μ) x = _
  simp_rw [hy]
  exact cells_sum_pointwise f h0 p hp x

end QuaternionEntropy

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace QuaternionEntropy

variable {E Ω Δ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω} {ν : Measure Δ}

lemma simple_interpolation_lp (A : E →L[ℝ] Lp ℝ 2 μ) (D : E →L[ℝ] Lp ℝ 2 ν)
    (u : Ω → E) (v : Δ → E) (hAf : ∀ y, (A y:Ω→ℝ)=ᵐ[μ] fun a=>⟪u a,y⟫)
    (hDf : ∀ y, (D y:Δ→ℝ)=ᵐ[ν] fun b=>⟪v b,y⟫) (hA : ‖A‖≤1) (hD : ‖D‖≤1)
    (f : SimpleFunc Ω ℝ) (g : SimpleFunc Δ ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν)
    (hf0 : ∀ x,0≤f x) (hg0 : ∀ x,0≤g x)
    (hfn : ‖hf.toLp f‖≤1) (hgn : ‖hg.toLp g‖≤1)
    (c t : ℝ) (hc : 0≤c) (hover : ∀ x y, |⟪u x,v y⟫|≤c) (ht : t∈Set.Icc (0:ℝ) 1)
    (hfp : MemLp (fun x=>(f x)^(1+t)) 2 μ) (hgp : MemLp (fun x=>(g x)^(1+t)) 2 ν) :
    |⟪A.adjoint (hfp.toLp _),D.adjoint (hgp.toLp _)⟫| ≤ c^t := by
  classical
  let S := cell f
  let T := cell g
  let hS := cell_measurable f
  let hT := cell_measurable g
  let hSm := cell_finite f hf
  let hTm := cell_finite g hg
  let a : ↥(posCells f) → ℝ := Subtype.val
  let b : ↥(posCells g) → ℝ := Subtype.val
  have heqf : indicSum S hS hSm a=hf.toLp f := by
    simpa [S,hS,hSm,a,Real.rpow_one] using cell_sum_lp f hf hf0 1 (by norm_num) (by simpa using hf)
  have heqg : indicSum T hT hTm b=hg.toLp g := by
    simpa [T,hT,hTm,b,Real.rpow_one] using cell_sum_lp g hg hg0 1 (by norm_num) (by simpa using hg)
  have ha : ∑ i,(a i)^2*μ.real (S i)≤1 := by
    rw [←indicSum_norm_sq S hS hSm (cell_disjoint f),heqf]
    nlinarith [norm_nonneg (hf.toLp f)]
  have hb : ∑ j,(b j)^2*ν.real (T j)≤1 := by
    rw [←indicSum_norm_sq T hT hTm (cell_disjoint g),heqg]
    nlinarith [norm_nonneg (hg.toLp g)]
  have h := simple_interpolation S T hS hT hSm hTm A D u v hAf hDf hA hD
    (cell_disjoint f) (cell_disjoint g) a b (cell_pos f) (cell_pos g) ha hb c t hc hover ht
  rw [strip_real_pair S T hS hT hSm hTm A D a b (cell_pos f) (cell_pos g) t] at h
  have hf' := cell_sum_lp f hf hf0 (1+t) (by linarith [ht.1]) hfp
  have hg' := cell_sum_lp g hg hg0 (1+t) (by linarith [ht.1]) hgp
  simpa [S,T,hS,hT,hSm,hTm,a,b,hf',hg',Complex.norm_real,Real.norm_eq_abs] using h

lemma pow_approx_le (a : Ω → ℝ) (ha : ∀ x,0≤a x) (ha1 : ∀ x,a x≤1)
    (hm : Measurable a) (n : ℕ) (x : Ω) (t : ℝ) (ht : 0≤t) :
    (posApprox a n x)^(1+t)≤a x := by
  by_cases hz : a x=0
  · have hf : posApprox a n x=0 := le_antisymm (by simpa [hz] using posApprox_le a ha hm n x) (posApprox_nonneg a n x)
    rw [hf,hz,Real.zero_rpow (by linarith : 1+t≠0)]
  have hpos := posApprox_nonneg a n x
  have hle := posApprox_le a ha hm n x
  calc
    _ ≤ (a x)^(1+t) := Real.rpow_le_rpow hpos hle (by linarith)
    _ ≤ (a x)^1 := Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (ha x) (Ne.symm hz)) (ha1 x) (by linarith)
    _ = _ := Real.rpow_one _

lemma pow_le_base (r : ℝ) (hr : 0≤r) (hr1 : r≤1) (t : ℝ) (ht : 0≤t) :
    r^(1+t)≤r := by
  by_cases hz:r=0
  · rw [hz,Real.zero_rpow (by linarith : 1+t≠0)]
  calc
    _ ≤ r^1 := Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hr (Ne.symm hz)) hr1 (by linarith)
    _ = _ := Real.rpow_one _

lemma pow_lp (a : Ω → ℝ) (ha : ∀ x,0≤a x) (ha1 : ∀ x,a x≤1)
    (hm : Measurable a) (hp : MemLp a 2 μ) (t : ℝ) (ht : 0≤t) :
    MemLp (fun x=>(a x)^(1+t)) 2 μ := by
  apply hp.mono' (((Real.continuous_rpow_const (by linarith : 0≤1+t)).measurable.comp hm).aestronglyMeasurable)
  filter_upwards with x
  change ‖(a x)^(1+t)‖≤a x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (ha x) _)]
  exact pow_le_base (a x) (ha x) (ha1 x) t ht

end QuaternionEntropy

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace QuaternionEntropy

variable {E Ω Δ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω} {ν : Measure Δ}

lemma approximation_norm (a : Ω → ℝ) (ha : ∀ x,0≤a x) (hm : Measurable a) (hp : MemLp a 2 μ)
    (hn : ‖hp.toLp a‖≤1) (n : ℕ) :
    ‖(posApprox_memLp a ha hm hp n).toLp (posApprox a n)‖≤1 := by
  rw [Lp.norm_toLp] at hn ⊢
  apply le_trans _ hn
  apply ENNReal.toReal_mono hp.ne
  apply eLpNorm_mono_ae_real (posApprox a n).measurable.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (posApprox_nonneg a n x)]
  exact posApprox_le a ha hm n x

lemma powers_tendsto (a : Ω → ℝ) (ha : ∀ x,0≤a x) (ha1 : ∀ x,a x≤1) (hm : Measurable a)
    (hfin : (∫⁻ x,ENNReal.ofReal ((a x)^2) ∂μ)≠∞) (t : ℝ) (ht : 0≤t)
    (happrox : ∀ n,MemLp (fun x=>(posApprox a n x)^(1+t)) 2 μ)
    (hp : MemLp (fun x=>(a x)^(1+t)) 2 μ) :
    Tendsto (fun n=>(happrox n).toLp _) atTop (𝓝 (hp.toLp _)) := by
  have hpow : 0≤1+t := by linarith
  apply l2_limit_of_order a ha hfin _ _ (hfLp:=happrox) (hgLp:=hp)
  · intro n
    exact (Real.continuous_rpow_const hpow).measurable.comp (posApprox a n).measurable
  · exact (Real.continuous_rpow_const hpow).measurable.comp hm
  · exact fun n x=>Real.rpow_nonneg (posApprox_nonneg a n x) _
  · exact fun n x=>pow_approx_le a ha ha1 hm n x t ht
  · exact fun x=>Real.rpow_nonneg (ha x) _
  · exact fun x=>pow_le_base (a x) (ha x) (ha1 x) t ht
  · intro x
    have hh := (Real.continuous_rpow_const hpow).continuousAt.tendsto.comp (posApprox_tendsto a ha hm x)
    simpa [Function.comp_def] using hh

lemma frame_interpolation (A : E →L[ℝ] Lp ℝ 2 μ) (D : E →L[ℝ] Lp ℝ 2 ν)
    (u : Ω → E) (v : Δ → E)
    (hAf : ∀ y, (A y:Ω→ℝ)=ᵐ[μ] fun x=>⟪u x,y⟫)
    (hDf : ∀ y, (D y:Δ→ℝ)=ᵐ[ν] fun x=>⟪v x,y⟫)
    (hA : ‖A‖≤1) (hD : ‖D‖≤1)
    (a : Ω → ℝ) (b : Δ → ℝ)
    (ha : ∀ x,0≤a x) (ha1 : ∀ x,a x≤1) (haM : Measurable a) (haL : MemLp a 2 μ)
    (hb : ∀ y,0≤b y) (hb1 : ∀ y,b y≤1) (hbM : Measurable b) (hbL : MemLp b 2 ν)
    (haN : ‖haL.toLp a‖≤1) (hbN : ‖hbL.toLp b‖≤1)
    (haF : (∫⁻ x,ENNReal.ofReal ((a x)^2) ∂μ)≠∞)
    (hbF : (∫⁻ x,ENNReal.ofReal ((b x)^2) ∂ν)≠∞)
    (c t : ℝ) (hc : 0≤c) (hov : ∀ x y, |⟪u x,v y⟫|≤c) (ht : t∈Set.Icc (0:ℝ) 1)
    (haP : MemLp (fun x=>(a x)^(1+t)) 2 μ) (hbP : MemLp (fun y=>(b y)^(1+t)) 2 ν) :
    |⟪A.adjoint (haP.toLp _),D.adjoint (hbP.toLp _)⟫| ≤ c^t := by
  let f := posApprox a
  let g := posApprox b
  let hf n := posApprox_memLp a ha haM haL n
  let hg n := posApprox_memLp b hb hbM hbL n
  let hfP n := pow_lp (f n) (posApprox_nonneg a n)
    (fun x=>(posApprox_le a ha haM n x).trans (ha1 x)) (f n).measurable (hf n) t ht.1
  let hgP n := pow_lp (g n) (posApprox_nonneg b n)
    (fun x=>(posApprox_le b hb hbM n x).trans (hb1 x)) (g n).measurable (hg n) t ht.1
  have hfl := powers_tendsto a ha ha1 haM haF t ht.1 hfP haP
  have hgl := powers_tendsto b hb hb1 hbM hbF t ht.1 hgP hbP
  have hx := (A.adjoint.continuous.continuousAt.tendsto.comp hfl)
  have hy := (D.adjoint.continuous.continuousAt.tendsto.comp hgl)
  have hh := (hx.inner (𝕜 := ℝ) hy).abs
  apply le_of_tendsto hh
  apply Eventually.of_forall
  intro n
  exact simple_interpolation_lp A D u v hAf hDf hA hD (f n) (g n) (hf n) (hg n)
    (posApprox_nonneg a n) (posApprox_nonneg b n)
    (approximation_norm a ha haM haL haN n) (approximation_norm b hb hbM hbL hbN n)
    c t hc hov ht (hfP n) (hgP n)

end QuaternionEntropy
