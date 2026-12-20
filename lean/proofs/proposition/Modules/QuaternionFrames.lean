import Target
import Mathlib

open scoped Quaternion
namespace QuaternionEntropy

variable {Q : Type*} [NormedAddCommGroup Q] [Module (MulOpposite (Quaternion ℝ)) Q]

structure InnerLaws (B : Q → Q → Quaternion ℝ) : Prop where
  self_real : ∀ x, B x x = ((B x x).re : Quaternion ℝ)
  self_nonneg : ∀ x, 0 ≤ (B x x).re
  definite : ∀ x, B x x = 0 → x = 0
  add_left : ∀ x y z, B (x+y) z=B x z+B y z
  smul_right : ∀ x y q, B x (MulOpposite.op q • y)=B x y*q
  symm : ∀ x y, B x y=star (B y x)
  norm_def : ∀ x, ‖x‖=Real.sqrt (B x x).re

variable {B : Q → Q → Quaternion ℝ} (h : InnerLaws B)

include h

lemma add_right (x y z : Q) : B x (y+z)=B x y+B x z := by
  rw [h.symm x (y+z),h.add_left,star_add,←h.symm x y,←h.symm x z]

lemma smul_left (x y : Q) (q : Quaternion ℝ) : B (MulOpposite.op q • x) y=star q*B x y := by
  rw [h.symm _ y,h.smul_right,star_mul,←h.symm x y]

lemma zero_left (x : Q) : B 0 x=0 := by
  have he : B 0 x=B 0 x+B 0 x := by simpa using h.add_left 0 0 x
  exact (add_eq_left.mp he.symm)

lemma zero_right (x : Q) : B x 0=0 := by rw [h.symm x 0,zero_left h,star_zero]

lemma norm_sq (x : Q) : ‖x‖^2=(B x x).re := by
  rw [h.norm_def,Real.sq_sqrt (h.self_nonneg x)]

lemma norm_smul (x : Q) (q : Quaternion ℝ) : ‖MulOpposite.op q • x‖=‖q‖*‖x‖ := by
  have he : B (MulOpposite.op q • x) (MulOpposite.op q • x)=
      (((B x x).re * Quaternion.normSq q:ℝ):Quaternion ℝ) := by
    rw [h.smul_right,smul_left h,h.self_real x]
    ext <;> simp [Quaternion.normSq_def] <;> ring
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [norm_sq h,he,Quaternion.re_coe,mul_pow,norm_sq h,Quaternion.normSq_eq_norm_mul_self]
  ring

lemma cauchy_schwarz (x y : Q) : ‖B x y‖ ≤ ‖x‖*‖y‖ := by
  by_cases hx:x=0
  · simp [hx,zero_left h]
  let a := (B x x).re
  let b := (B y y).re
  let q := B x y
  have ha : 0<a := by
    by_contra! he
    have hz : a=0 := le_antisymm he (h.self_nonneg x)
    apply hx
    apply h.definite
    rw [h.self_real x]
    change (a:Quaternion ℝ)=0
    rw [hz]
    simp
  let z := MulOpposite.op q • x + MulOpposite.op (-(a:Quaternion ℝ)) • y
  have hz := h.self_nonneg z
  have hh : (B z z).re = a*(a*b-Quaternion.normSq q) := by
    change (B (MulOpposite.op q • x + MulOpposite.op (-(a:Quaternion ℝ)) • y)
        (MulOpposite.op q • x + MulOpposite.op (-(a:Quaternion ℝ)) • y)).re = _
    rw [h.add_left,add_right h,add_right h]
    simp only [h.smul_right,smul_left h]
    conv_lhs => rw [h.self_real x,h.self_real y]
    change (star q * (a:Quaternion ℝ)*q+star q*B x y*(-(a:Quaternion ℝ))+
      (star (-(a:Quaternion ℝ))*B y x*q+star (-(a:Quaternion ℝ))*(b:Quaternion ℝ)*(-(a:Quaternion ℝ)))).re=_
    rw [h.symm y x]
    change (star q * (a:Quaternion ℝ)*q+star q*q*(-(a:Quaternion ℝ))+
      (star (-(a:Quaternion ℝ))*star q*q+star (-(a:Quaternion ℝ))*(b:Quaternion ℝ)*(-(a:Quaternion ℝ)))).re=_
    simp [Quaternion.re_mul,Quaternion.normSq_def] <;> ring
  rw [hh] at hz
  have hc : Quaternion.normSq q ≤ a*b := by nlinarith [nonneg_of_mul_nonneg_right hz ha]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,norm_sq h,norm_sq h]
  rw [Quaternion.normSq_eq_norm_mul_self] at hc
  dsimp [a,b,q] at hc
  nlinarith

end QuaternionEntropy

open scoped Quaternion
namespace QuaternionEntropy

variable {Q : Type*} [NormedAddCommGroup Q] [Module (MulOpposite (Quaternion ℝ)) Q]
variable {B : Q → Q → Quaternion ℝ} (h : InnerLaws B)

@[instance_reducible]
noncomputable def realModule : Module ℝ Q :=
  Module.compHom Q (algebraMap ℝ (MulOpposite (Quaternion ℝ)))

@[instance_reducible]
noncomputable def realNormedSpace : NormedSpace ℝ Q := by
  letI : Module ℝ Q := realModule
  exact { ‹Module ℝ Q› with
    norm_smul_le := fun r x => by
      change ‖MulOpposite.op (r:Quaternion ℝ) • x‖ ≤ ‖r‖*‖x‖
      rw [norm_smul h]
      simp }

@[instance_reducible]
noncomputable def realHilbert : InnerProductSpace ℝ Q := by
  letI : NormedSpace ℝ Q := realNormedSpace h
  exact {
    ‹NormedSpace ℝ Q› with
    inner := fun x y => (B x y).re
    norm_sq_eq_re_inner := fun x => norm_sq h x
    conj_inner_symm := fun x y => by
      have he := congrArg (fun q : Quaternion ℝ => q.re) (h.symm x y)
      simpa using he.symm
    add_left := fun x y z => by
      change (B (x+y) z).re=(B x z).re+(B y z).re
      rw [h.add_left]
      rfl
    smul_left := fun x y r => by
      change (B (MulOpposite.op (r:Quaternion ℝ) • x) y).re=r*(B x y).re
      rw [smul_left h]
      simp }

lemma real_inner_eq (x y : Q) :
    @inner ℝ Q (realHilbert h).toInner x y=(B x y).re := rfl

end QuaternionEntropy

open MeasureTheory Set
open scoped Quaternion ENNReal
namespace QuaternionEntropy

variable {Q : Type*} [NormedAddCommGroup Q] [Module (MulOpposite (Quaternion ℝ)) Q]
variable {B : Q → Q → Quaternion ℝ} (h : InnerLaws B)
include h

noncomputable def normalized (x : Q) : Q :=
  MulOpposite.op ((‖x‖⁻¹:ℝ):Quaternion ℝ) • x

lemma normalized_norm (x : Q) (hx : x≠0) : ‖normalized x‖=1 := by
  rw [normalized,norm_smul h,Quaternion.norm_coe,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma normalized_amplitude_pos (x v : Q) (hx : x≠0) (hv : B v x≠0) : 0<‖B v (normalized x)‖ := by
  apply norm_pos_iff.mpr
  rw [normalized,h.smul_right]
  apply mul_ne_zero hv
  intro hz
  have hh := congrArg norm hz
  rw [Quaternion.norm_coe, norm_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hh
  exact inv_ne_zero (norm_ne_zero_iff.mpr hx) hh

lemma amplitude_le_one (x v : Q) (hx : ‖x‖=1) (hv : ‖v‖≤1) : ‖B v x‖≤1 := by
  have he := cauchy_schwarz h v x
  rw [hx,mul_one] at he
  exact he.trans hv

lemma overlap_bounds {Ω Δ : Type*} (τ : Ω → Q) (ω : Δ → Q)
    (hτ : ∀ a,‖τ a‖≤1) (hω : ∀ b,‖ω b‖≤1) :
    let c := sSup (Set.range (fun i : Ω × Δ => ‖B (τ i.1) (ω i.2)‖))
    0≤c ∧ c≤1 := by
  dsimp only
  have he (a : Ω) (b : Δ) : ‖B (τ a) (ω b)‖≤1 := calc
    _ ≤ ‖τ a‖*‖ω b‖ := cauchy_schwarz h _ _
    _ ≤ 1*1 := mul_le_mul (hτ a) (hω b) (norm_nonneg _) (by norm_num)
    _ = 1 := by ring
  by_cases hn : Nonempty (Ω × Δ)
  · have hbd : BddAbove (Set.range (fun i : Ω × Δ => ‖B (τ i.1) (ω i.2)‖)) :=
      ⟨1,by rintro _ ⟨⟨a,b⟩,rfl⟩; exact he a b⟩
    obtain ⟨⟨a,b⟩⟩ := hn
    exact ⟨(norm_nonneg _).trans (le_csSup hbd ⟨(a,b),rfl⟩),
      csSup_le ⟨_,⟨(a,b),rfl⟩⟩ (by rintro _ ⟨⟨a',b'⟩,rfl⟩; exact he a' b')⟩
  · have hr : Set.range (fun i : Ω × Δ => ‖B (τ i.1) (ω i.2)‖)=∅ := by
      ext z; simp only [Set.mem_range,Set.mem_empty_iff_false,iff_false]
      rintro ⟨i,hi⟩
      exact hn ⟨i⟩
    simp [hr]

omit [NormedAddCommGroup Q] [Module (MulOpposite (Quaternion ℝ)) Q] h in
lemma neg_log_nonneg {c : ℝ} (hc : 0≤c) (hc1 : c≤1) : 0≤ -2*Real.log c := by
  by_cases hz:c=0
  · simp [hz]
  have hl := Real.log_nonpos hc hc1
  linarith

end QuaternionEntropy

open scoped Quaternion ENNReal
namespace QuaternionEntropy

variable {Q : Type*} [NormedAddCommGroup Q] [Module (MulOpposite (Quaternion ℝ)) Q]
variable {B : Q → Q → Quaternion ℝ} (h : InnerLaws B)

noncomputable def phase (q : Quaternion ℝ) : Quaternion ℝ :=
  q * ((‖q‖⁻¹:ℝ):Quaternion ℝ)

lemma phase_norm (q : Quaternion ℝ) (hq : q≠0) : ‖phase q‖=1 := by
  rw [phase,norm_mul,Quaternion.norm_coe,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq)]

lemma phase_inner (q : Quaternion ℝ) (hq : q≠0) : (star (phase q)*q).re=‖q‖ := by
  have hn : ‖q‖≠0 := norm_ne_zero_iff.mpr hq
  have hh : (star (phase q)*q).re=‖q‖⁻¹*Quaternion.normSq q := by
    simp [phase,Quaternion.normSq_def, - Quaternion.coe_inv]
    ring
  rw [hh,Quaternion.normSq_eq_norm_mul_self]
  field_simp

noncomputable def adjusted (x v : Q) : Q := MulOpposite.op (phase (B v x)) • v

include h

lemma adjusted_inner (x v : Q) (hv : B v x≠0) :
    (B (adjusted (B:=B) x v) x).re=‖B v x‖ := by
  rw [adjusted,smul_left h,phase_inner _ hv]

lemma adjusted_pair_norm (x v w : Q) (hv : B v x≠0) (hw : B w x≠0) :
    ‖B (adjusted (B:=B) x v) (adjusted (B:=B) x w)‖=‖B v w‖ := by
  rw [adjusted,adjusted,h.smul_right,smul_left h,norm_mul,norm_mul,norm_star,phase_norm _ hv,phase_norm _ hw,one_mul,mul_one]

omit [NormedAddCommGroup Q] [Module (MulOpposite (Quaternion ℝ)) Q] h in
lemma abs_re_le_norm (q : Quaternion ℝ) : |q.re|≤‖q‖ := by
  have he := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def'] at he
  have hq : q.re^2≤‖q‖^2 := by nlinarith [sq_nonneg q.imI,sq_nonneg q.imJ,sq_nonneg q.imK]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hq)

lemma adjusted_coeff_bound (x v y : Q) (hv : B v x≠0) :
    |(B (adjusted (B:=B) x v) y).re|≤‖B v y‖ := by
  rw [adjusted]
  have he := abs_re_le_norm (B (MulOpposite.op (phase (B v x)) • v) y)
  rw [smul_left h,norm_mul,norm_star,phase_norm _ hv,one_mul] at he
  rw [smul_left h]
  exact he

end QuaternionEntropy

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace QuaternionEntropy

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]
variable (μ : Measure Ω) (u : Ω → E)

noncomputable def analysisLinear
    (hm : ∀ y : E, MemLp (fun a => ⟪u a,y⟫) 2 μ) :
    E →ₗ[ℝ] Lp ℝ 2 μ where
  toFun y := (hm y).toLp _
  map_add' y z := by
    rw [←MemLp.toLp_add (hm y) (hm z)]
    apply MemLp.toLp_congr
    filter_upwards with a
    exact inner_add_right _ _ _
  map_smul' r y := by
    change (hm (r • y)).toLp _ = r • (hm y).toLp _
    rw [←MemLp.toLp_const_smul r (hm y)]
    apply MemLp.toLp_congr
    filter_upwards with a
    simp [inner_smul_right]

lemma analysisLinear_norm
    (hm : ∀ y : E, MemLp (fun a => ⟪u a,y⟫) 2 μ)
    (hb : ∀ y : E,eLpNorm (fun a => ⟪u a,y⟫) 2 μ≤ENNReal.ofReal ‖y‖)
    (y : E) : ‖analysisLinear μ u hm y‖≤‖y‖ := by
  change ‖(hm y).toLp _‖≤‖y‖
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb y)).trans_eq (ENNReal.toReal_ofReal (norm_nonneg _))

noncomputable def analysisMap
    (hm : ∀ y : E, MemLp (fun a => ⟪u a,y⟫) 2 μ)
    (hb : ∀ y : E,eLpNorm (fun a => ⟪u a,y⟫) 2 μ≤ENNReal.ofReal ‖y‖) :
    E →L[ℝ] Lp ℝ 2 μ :=
  (analysisLinear μ u hm).mkContinuous 1 (fun y=>by simpa using analysisLinear_norm μ u hm hb y)

lemma analysisMap_coe
    (hm : ∀ y : E, MemLp (fun a => ⟪u a,y⟫) 2 μ)
    (hb : ∀ y : E,eLpNorm (fun a => ⟪u a,y⟫) 2 μ≤ENNReal.ofReal ‖y‖) (y : E) :
    (analysisMap μ u hm hb y : Ω → ℝ)=ᵐ[μ] fun a=>⟪u a,y⟫ :=
  (hm y).coeFn_toLp

lemma analysisMap_norm
    (hm : ∀ y : E, MemLp (fun a => ⟪u a,y⟫) 2 μ)
    (hb : ∀ y : E,eLpNorm (fun a => ⟪u a,y⟫) 2 μ≤ENNReal.ofReal ‖y‖) :
    ‖analysisMap μ u hm hb‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  change ‖analysisLinear μ u hm y‖ ≤ 1*‖y‖
  simpa using analysisLinear_norm μ u hm hb y

lemma adjoint_fixes [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (hT : ‖T‖≤1) (x : E) (hx : ‖T x‖=‖x‖) :
    T.adjoint (T x)=x := by
  have he : ⟪T.adjoint (T x),x⟫=‖x‖^2 := by
    rw [T.adjoint_inner_left,real_inner_self_eq_norm_sq,hx]
  have hn : ‖T.adjoint (T x)‖≤‖x‖ := calc
    _ ≤ ‖T.adjoint‖*‖T x‖ := T.adjoint.le_opNorm _
    _ ≤ 1*‖x‖ := by rw [hx,ContinuousLinearMap.adjoint.norm_map]; exact mul_le_mul_of_nonneg_right hT (norm_nonneg _)
    _ = ‖x‖ := one_mul _
  have hh := norm_sub_sq_real (T.adjoint (T x)) x
  rw [he] at hh
  have hz : ‖T.adjoint (T x)-x‖=0 := by nlinarith [norm_nonneg (T.adjoint (T x)-x),norm_nonneg x,norm_nonneg (T.adjoint (T x))]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end QuaternionEntropy

open MeasureTheory
open scoped Quaternion ENNReal RealInnerProductSpace
namespace QuaternionEntropy

variable {Q Ω : Type*} [NormedAddCommGroup Q] [Module (MulOpposite (Quaternion ℝ)) Q]
variable [MeasurableSpace Ω]
noncomputable local instance : MeasurableSpace (Quaternion ℝ) := borel (Quaternion ℝ)

local instance : BorelSpace (Quaternion ℝ) := ⟨rfl⟩

variable {B : Q → Q → Quaternion ℝ} (h : InnerLaws B)
include h

lemma adjusted_measurable (τ : Ω → Q) (hm : ∀ y, Measurable (fun a => B (τ a) y))
    (x y : Q) : Measurable (fun a => (B (adjusted (B:=B) x (τ a)) y).re) := by
  have hc : (fun a => (B (adjusted (B:=B) x (τ a)) y).re) =
      fun a => (star (phase (B (τ a) x))*B (τ a) y).re := by
    funext a
    rw [adjusted,smul_left h]
  rw [hc]
  have hp : Measurable phase := by
    unfold phase
    exact measurable_id.mul (Quaternion.continuous_coe.measurable.comp (measurable_norm.inv))
  exact Quaternion.continuous_re.measurable.comp ((continuous_star.measurable.comp (hp.comp (hm x))).mul (hm y))

lemma adjusted_lp_control (μ : Measure Ω) (τ : Ω → Q) (x : Q)
    (hm : ∀ y, Measurable (fun a => B (τ a) y))
    (hP : ∀ y, (∫⁻ a, ENNReal.ofReal (‖B (τ a) y‖^2) ∂μ)=ENNReal.ofReal (‖y‖^2))
    (hx : ∀ a, B (τ a) x≠0) (y : Q) :
    MemLp (fun a => (B (adjusted (B:=B) x (τ a)) y).re) 2 μ ∧
    eLpNorm (fun a => (B (adjusted (B:=B) x (τ a)) y).re) 2 μ ≤ ENNReal.ofReal ‖y‖ := by
  let f := fun a => (B (adjusted (B:=B) x (τ a)) y).re
  have hmeas : Measurable f := adjusted_measurable h τ hm x y
  have hint : (∫⁻ a, ‖f a‖ₑ ^ (2:ℝ) ∂μ) ≤ ENNReal.ofReal (‖y‖^2) := by
    rw [←hP y]
    apply lintegral_mono
    intro a
    have hh := adjusted_coeff_bound h x (τ a) y (hx a)
    change |f a| ≤ ‖B (τ a) y‖ at hh
    change ‖f a‖ₑ ^ (2:ℝ) ≤ ENNReal.ofReal (‖B (τ a) y‖^2)
    rw [ENNReal.rpow_two,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2)
  have hnorm : eLpNorm f 2 μ ≤ ENNReal.ofReal ‖y‖ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmeas.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    calc
      _ ≤ (ENNReal.ofReal (‖y‖^2))^(1/2:ℝ) := ENNReal.rpow_le_rpow hint (by norm_num)
      _ = ENNReal.ofReal ‖y‖ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),←Real.rpow_natCast,
          ←Real.rpow_mul (norm_nonneg _)]
        norm_num
  change MemLp f 2 μ ∧ eLpNorm f 2 μ ≤ ENNReal.ofReal ‖y‖
  exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top,hnorm⟩

lemma adjusted_lp_exact (μ : Measure Ω) (τ : Ω → Q) (x : Q)
    (hm : ∀ y, Measurable (fun a => B (τ a) y))
    (hP : ∀ y, (∫⁻ a, ENNReal.ofReal (‖B (τ a) y‖^2) ∂μ)=ENNReal.ofReal (‖y‖^2))
    (hx : ∀ a, B (τ a) x≠0) :
    eLpNorm (fun a => (B (adjusted (B:=B) x (τ a)) x).re) 2 μ = ENNReal.ofReal ‖x‖ := by
  let f := fun a => (B (adjusted (B:=B) x (τ a)) x).re
  have hmeas : Measurable f := adjusted_measurable h τ hm x x
  have hint : (∫⁻ a, ‖f a‖ₑ ^ (2:ℝ) ∂μ) = ENNReal.ofReal (‖x‖^2) := by
    rw [←hP x]
    apply lintegral_congr
    intro a
    change ‖f a‖ₑ ^ (2:ℝ) = ENNReal.ofReal (‖B (τ a) x‖^2)
    have ha : f a=‖B (τ a) x‖ := adjusted_inner h x (τ a) (hx a)
    rw [ENNReal.rpow_two,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),ha,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  change eLpNorm f 2 μ=_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmeas.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  rw [hint]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),←Real.rpow_natCast,
    ←Real.rpow_mul (norm_nonneg _)]
  norm_num

lemma exists_adjusted_analysis (μ : Measure Ω) (τ : Ω → Q) (x : Q)
    (hm : ∀ y, Measurable (fun a => B (τ a) y))
    (hP : ∀ y, (∫⁻ a, ENNReal.ofReal (‖B (τ a) y‖^2) ∂μ)=ENNReal.ofReal (‖y‖^2))
    (hx : ∀ a, B (τ a) x≠0) :
    letI : InnerProductSpace ℝ Q := realHilbert h
    ∃ A : Q →L[ℝ] Lp ℝ 2 μ, ‖A‖≤1 ∧
      (∀ y, (A y:Ω→ℝ)=ᵐ[μ] fun a => (B (adjusted (B:=B) x (τ a)) y).re) ∧ ‖A x‖=‖x‖ := by
  letI : InnerProductSpace ℝ Q := realHilbert h
  let u := fun a => adjusted (B:=B) x (τ a)
  have hp (y : Q) : MemLp (fun a => ⟪u a,y⟫) 2 μ :=
    (adjusted_lp_control h μ τ x hm hP hx y).1
  have hb (y : Q) : eLpNorm (fun a => ⟪u a,y⟫) 2 μ≤ENNReal.ofReal ‖y‖ :=
    (adjusted_lp_control h μ τ x hm hP hx y).2
  let A := analysisMap μ u hp hb
  refine ⟨A,analysisMap_norm μ u hp hb,fun y=>analysisMap_coe μ u hp hb y,?_⟩
  change ‖(hp x).toLp _‖=‖x‖
  rw [Lp.norm_toLp]
  change (eLpNorm (fun a => (B (adjusted (B:=B) x (τ a)) x).re) 2 μ).toReal=_
  rw [adjusted_lp_exact h μ τ x hm hP hx,ENNReal.toReal_ofReal (norm_nonneg _)]

end QuaternionEntropy
