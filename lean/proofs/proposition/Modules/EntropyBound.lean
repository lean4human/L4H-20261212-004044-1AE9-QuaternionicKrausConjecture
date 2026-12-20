import QuaternionFrames
import FrameInterpolation

open Filter
open scoped Topology
namespace QuaternionEntropy

noncomputable def loss (r t : ℝ) : ℝ := 1-Real.exp (t*Real.log r)

lemma loss_nonneg (r t : ℝ) (hr : 0≤r) (hr1 : r≤1) (ht : 0≤t) :
    0≤loss r t := by
  unfold loss
  apply sub_nonneg.mpr
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (Real.log_nonpos hr hr1))

lemma loss_le_log (r t : ℝ) : loss r t ≤ t*(-Real.log r) := by
  unfold loss
  nlinarith only [Real.add_one_le_exp (t*Real.log r)]

lemma loss_le_one (r t : ℝ) : loss r t≤1 := by
  unfold loss
  linarith [Real.exp_pos (t*Real.log r)]

lemma loss_slope (r : ℝ) :
    Tendsto (fun t=>loss r t/t) (𝓝[>] (0:ℝ)) (𝓝 (-Real.log r)) := by
  have hd : HasDerivAt (fun t : ℝ=>loss r t) (-Real.log r) 0 := by
    unfold loss
    have h := (((hasDerivAt_id (0:ℝ)).mul_const (Real.log r)).exp).const_sub (1:ℝ)
    simpa using h
  have h := hd.tendsto_slope_zero_right
  simpa [smul_eq_mul,loss,div_eq_inv_mul] using h

lemma loss_sq_slope (r : ℝ) :
    Tendsto (fun t=>loss r t^2/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 : Tendsto (loss r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (loss r) := by unfold loss; fun_prop
    have ht : Tendsto (loss r) (𝓝[>] (0:ℝ)) (𝓝 (loss r 0)) :=
      (hc.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi 0)
    simpa [loss] using ht
  have hh := (loss_slope r).mul h0
  simp only [mul_zero] at hh
  convert hh using 1
  funext t
  rw [pow_two]
  ring

lemma loss_eq_rpow (r t : ℝ) (hr : 0<r) : loss r t=1-r^t := by
  rw [loss,Real.rpow_def_of_pos hr,mul_comm]

end QuaternionEntropy

open Filter MeasureTheory
open scoped Topology ENNReal
namespace QuaternionEntropy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def entropyHalf (r : ℝ) : ℝ := r^2*(-Real.log r)

lemma entropyHalf_nonneg (r : ℝ) (hr : 0≤r) (hr1 : r≤1) : 0≤entropyHalf r :=
  mul_nonneg (sq_nonneg _) (neg_nonneg.mpr (Real.log_nonpos hr hr1))

lemma loss_integral_bound (a : Ω → ℝ) (hm : Measurable a) (ha : ∀ x,0≤a x)
    (ha1 : ∀ x,a x≤1) (hi : Integrable (fun x=>entropyHalf (a x)) μ) (t : ℝ) (ht : 0≤t) :
    (∫ x, (a x)^2*loss (a x) t ∂μ) ≤ t*(∫ x,entropyHalf (a x) ∂μ) := by
  have hf0 (x : Ω) : 0≤(a x)^2*loss (a x) t := mul_nonneg (sq_nonneg _) (loss_nonneg _ _ (ha x) (ha1 x) ht)
  have hb (x : Ω) : (a x)^2*loss (a x) t≤t*entropyHalf (a x) := by
    have hh := mul_le_mul_of_nonneg_left (loss_le_log (a x) t) (sq_nonneg (a x))
    unfold entropyHalf
    linarith only [hh,show (a x)^2*(t*(-Real.log (a x)))=t*((a x)^2*(-Real.log (a x))) by ring]
  have hfM : Measurable (fun x=>(a x)^2*loss (a x) t) := by
    unfold loss
    exact (hm.pow_const _).mul (measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_const.mul (Real.measurable_log.comp hm))))
  have hti := hi.const_mul t
  have hfi := hti.mono' hfM.aestronglyMeasurable (Eventually.of_forall fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf0 x)]; exact hb x)
  rw [←integral_const_mul]
  exact integral_mono hfi hti hb

lemma loss_error_tendsto (a : Ω → ℝ) (hm : Measurable a) (ha : ∀ x,0≤a x)
    (ha1 : ∀ x,a x≤1) (hi : Integrable (fun x=>entropyHalf (a x)) μ) :
    Tendsto (fun t : ℝ=>(∫ x,(a x)^2*loss (a x) t ^2 ∂μ)/t) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [←integral_div]
  have hh := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=𝓝[>] (0:ℝ))
    (F:=fun t x=>(a x)^2*loss (a x) t ^2/t) (f:=fun _=>0)
    (fun x=>entropyHalf (a x)) ?_ ?_ hi ?_
  · simpa using hh
  · apply Eventually.of_forall
    intro t
    unfold loss
    apply Measurable.aestronglyMeasurable
    exact ((hm.pow_const _).mul ((measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Real.measurable_log.comp hm)))).pow_const _)).div_const t
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    filter_upwards with x
    have h0 := loss_nonneg (a x) t (ha x) (ha1 x) ht'.le
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (by positivity) ht'.le)]
    apply (div_le_iff₀ ht').mpr
    have h1 : loss (a x) t ^2 ≤ loss (a x) t := by
      nlinarith [mul_nonneg h0 (show 0≤1-loss (a x) t by linarith [loss_le_one (a x) t])]
    have h2 := h1.trans (loss_le_log (a x) t)
    unfold entropyHalf
    calc
      _ ≤ (a x)^2*(t*(-Real.log (a x))) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  · filter_upwards with x
    have h := (loss_sq_slope (a x)).const_mul ((a x)^2)
    simpa [mul_div_assoc] using h

end QuaternionEntropy

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace QuaternionEntropy

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace Ω] {μ : Measure Ω}

lemma adjoint_contraction (A : E →L[ℝ] Lp ℝ 2 μ) (hA : ‖A‖≤1) (f : Lp ℝ 2 μ) :
    ‖A.adjoint f‖≤‖f‖ := calc
  _ ≤ ‖A.adjoint‖*‖f‖ := A.adjoint.le_opNorm _
  _ ≤ 1*‖f‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  _ = _ := one_mul _

lemma amplitude_difference (r t : ℝ) (hr : 0<r) : r-r^(1+t)=r*loss r t := by
  rw [loss_eq_rpow _ _ hr,Real.rpow_add hr,Real.rpow_one]
  ring

lemma lp_loss_pair (a : Ω → ℝ) (ha : ∀ x,0<a x) (haL : MemLp a 2 μ)
    (t : ℝ) (hp : MemLp (fun x=>(a x)^(1+t)) 2 μ) :
    ⟪haL.toLp a-hp.toLp _,haL.toLp a⟫ = ∫ x,(a x)^2*loss (a x) t ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (haL.toLp a) (hp.toLp _),haL.coeFn_toLp,hp.coeFn_toLp] with x h₁ h₂ h₃
  rw [h₁]
  change ⟪(haL.toLp a) x-(hp.toLp _) x,(haL.toLp a) x⟫=_
  rw [h₂,h₃,amplitude_difference _ _ (ha x)]
  rw [RCLike.inner_apply, RCLike.conj_to_real]
  ring

lemma lp_loss_norm (a : Ω → ℝ) (ha : ∀ x,0<a x) (haL : MemLp a 2 μ)
    (t : ℝ) (hp : MemLp (fun x=>(a x)^(1+t)) 2 μ) :
    ‖haL.toLp a-hp.toLp _‖^2 = ∫ x,(a x)^2*loss (a x) t ^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (haL.toLp a) (hp.toLp _),haL.coeFn_toLp,hp.coeFn_toLp] with x h₁ h₂ h₃
  rw [h₁]
  change ⟪(haL.toLp a) x-(hp.toLp _) x,(haL.toLp a) x-(hp.toLp _) x⟫=_
  rw [h₂,h₃,amplitude_difference _ _ (ha x)]
  change (a x*loss (a x) t)*(a x*loss (a x) t)=_
  ring

lemma synthesis_loss (A : E →L[ℝ] Lp ℝ 2 μ) (hA : ‖A‖≤1) (x : E)
    (a : Ω → ℝ) (ha : ∀ w,0<a w) (haL : MemLp a 2 μ)
    (hAx : A x=haL.toLp a) (hrecover : A.adjoint (A x)=x)
    (t : ℝ) (hp : MemLp (fun w => (a w)^(1+t)) 2 μ) :
    let e := x-A.adjoint (hp.toLp _)
    ⟪e,x⟫ = (∫ w,(a w)^2*loss (a w) t ∂μ) ∧
    ‖e‖^2 ≤ ∫ w,(a w)^2*loss (a w) t ^2 ∂μ := by
  have he : x-A.adjoint (hp.toLp _) = A.adjoint (haL.toLp a-hp.toLp _) := by
    rw [map_sub,←hAx,hrecover]
  change ⟪x-A.adjoint (hp.toLp _),x⟫ = _ ∧ ‖x-A.adjoint (hp.toLp _)‖^2 ≤ _
  rw [he]
  constructor
  · rw [A.adjoint_inner_left,hAx]
    exact lp_loss_pair a ha haL t hp
  · rw [←lp_loss_norm a ha haL t hp]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (adjoint_contraction A hA _)

end QuaternionEntropy

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
namespace QuaternionEntropy

variable {E Ω Δ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω} {ν : Measure Δ}

lemma synthesis_entropy (A : E →L[ℝ] Lp ℝ 2 μ) (D : E →L[ℝ] Lp ℝ 2 ν)
    (hA : ‖A‖ ≤ 1) (hD : ‖D‖ ≤ 1) (x : E) (hx : ‖x‖ = 1)
    (a : Ω → ℝ) (b : Δ → ℝ)
    (ha : ∀ w, 0 < a w) (hb : ∀ w, 0 < b w) (ha1 : ∀ w, a w ≤ 1) (hb1 : ∀ w, b w ≤ 1)
    (haM : Measurable a) (hbM : Measurable b) (haL : MemLp a 2 μ) (hbL : MemLp b 2 ν)
    (hAx : A x = haL.toLp a) (hDx : D x = hbL.toLp b)
    (haN : ‖A x‖ = 1) (hbN : ‖D x‖ = 1)
    (haI : Integrable (fun w => entropyHalf (a w)) μ) (hbI : Integrable (fun w => entropyHalf (b w)) ν)
    (c : ℝ) (hc : 0 < c)
    (hinterp : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ (haP : MemLp (fun w => (a w)^(1+t)) 2 μ) (hbP : MemLp (fun w => (b w)^(1+t)) 2 ν),
        |⟪A.adjoint (haP.toLp _), D.adjoint (hbP.toLp _)⟫| ≤ c^t) :
    -Real.log c ≤ (∫ w,entropyHalf (a w) ∂μ)+(∫ w,entropyHalf (b w) ∂ν) := by
  let H := (∫ w,entropyHalf (a w) ∂μ)+(∫ w,entropyHalf (b w) ∂ν)
  let I (t : ℝ) := ∫ w,(a w)^2*loss (a w) t ^2 ∂μ
  let J (t : ℝ) := ∫ w,(b w)^2*loss (b w) t ^2 ∂ν
  have hI := loss_error_tendsto a haM (fun w => (ha w).le) ha1 haI
  have hJ := loss_error_tendsto b hbM (fun w => (hb w).le) hb1 hbI
  have hlim : Tendsto (fun t => H+(I t/t+J t/t)/2) (𝓝[>] (0:ℝ)) (𝓝 H) := by
    have h := (tendsto_const_nhds (x:=H)).add ((hI.add hJ).div_const 2)
    simpa [I,J] using h
  apply le_of_tendsto_of_tendsto (loss_slope c) hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht1
  have ht' : 0<t := ht
  have hp := pow_lp a (fun w => (ha w).le) ha1 haM haL t ht'.le
  have hq := pow_lp b (fun w => (hb w).le) hb1 hbM hbL t ht'.le
  let X := A.adjoint (hp.toLp _)
  let Y := D.adjoint (hq.toLp _)
  let e := x-X
  let f := x-Y
  have he := synthesis_loss A hA x a ha haL hAx (adjoint_fixes A hA x (haN.trans hx.symm)) t hp
  have hf := synthesis_loss D hD x b hb hbL hDx (adjoint_fixes D hD x (hbN.trans hx.symm)) t hq
  have hsplit : 1-⟪X,Y⟫=⟪e,x⟫+⟪f,x⟫-⟪e,f⟫ := by
    have xx : ⟪x,x⟫=1 := by rw [real_inner_self_eq_norm_sq,hx,one_pow]
    simp only [e,f,inner_sub_left,inner_sub_right,xx]
    rw [real_inner_comm Y x]
    ring
  have hcross : -⟪e,f⟫ ≤ (I t+J t)/2 := by
    have h := real_inner_le_norm (-e) f
    rw [inner_neg_left,norm_neg] at h
    change ⟪e,x⟫ = _ ∧ ‖e‖^2 ≤ I t at he
    change ⟪f,x⟫ = _ ∧ ‖f‖^2 ≤ J t at hf
    nlinarith [sq_nonneg (‖e‖-‖f‖),he.2,hf.2]
  have hleft : loss c t ≤ 1-⟪X,Y⟫ := by
    rw [loss_eq_rpow _ _ hc]
    exact sub_le_sub_left ((le_abs_self _).trans (hinterp t ht' ht1.le hp hq)) _
  have h1 := loss_integral_bound a haM (fun w => (ha w).le) ha1 haI t ht'.le
  have h2 := loss_integral_bound b hbM (fun w => (hb w).le) hb1 hbI t ht'.le
  change ⟪e,x⟫ = _ ∧ ‖e‖^2 ≤ I t at he
  change ⟪f,x⟫ = _ ∧ ‖f‖^2 ≤ J t at hf
  have hbnd : loss c t ≤ t*H+(I t+J t)/2 := by
    rw [hsplit,he.1,hf.1] at hleft
    dsimp [H]
    linarith only [hleft,h1,h2,hcross]
  apply (div_le_iff₀ ht').mpr
  convert hbnd using 1
  field_simp [ht'.ne']

end QuaternionEntropy

open MeasureTheory Set
open scoped Quaternion ENNReal RealInnerProductSpace
namespace QuaternionEntropy

lemma entropy_half_finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : Ω → ℝ) (hm : Measurable a) (ha : ∀ x, 0 < a x) (ha1 : ∀ x, a x ≤ 1)
    (hfin : (∫⁻ x, ENNReal.ofReal (-(a x)^2 * Real.log ((a x)^2)) ∂μ) ≠ ∞) :
    Integrable (fun x => entropyHalf (a x)) μ := by
  have hm' : Measurable (fun x => entropyHalf (a x)) :=
    (hm.pow_const _).mul (Real.measurable_log.comp hm).neg
  refine ⟨hm'.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).mpr ?_⟩
  · exact Filter.Eventually.of_forall fun x => entropyHalf_nonneg _ (ha x).le (ha1 x)
  · apply lt_of_le_of_lt _ hfin.lt_top
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    rw [Real.log_pow]
    simp only [Nat.cast_ofNat]
    have hh := entropyHalf_nonneg (a x) (ha x).le (ha1 x)
    unfold entropyHalf at hh ⊢
    nlinarith only [hh]

lemma entropy_half_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : Ω → ℝ) (ha : ∀ x, 0 < a x) (ha1 : ∀ x, a x ≤ 1)
    (hi : Integrable (fun x => entropyHalf (a x)) μ) :
    (∫⁻ x, ENNReal.ofReal (-(a x)^2 * Real.log ((a x)^2)) ∂μ) =
      ENNReal.ofReal (2*(∫ x, entropyHalf (a x) ∂μ)) := by
  rw [←integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul 2)
    (Filter.Eventually.of_forall fun x=>mul_nonneg (by norm_num) (entropyHalf_nonneg _ (ha x).le (ha1 x)))]
  apply lintegral_congr
  intro x
  congr 1
  rw [Real.log_pow]
  simp only [Nat.cast_ofNat]
  unfold entropyHalf
  ring

lemma quaternion_entropy {Q : Type*} [NormedAddCommGroup Q] [Module (MulOpposite (Quaternion ℝ)) Q] [CompleteSpace Q]
    {B : Q → Q → Quaternion ℝ} (h : InnerLaws B)
    {Ω Δ : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] (μ : Measure Ω) (ν : Measure Δ)
    (τ : Ω → Q) (ω : Δ → Q)
    (hτM : letI : MeasurableSpace (Quaternion ℝ) := borel (Quaternion ℝ)
      ∀ y, Measurable (fun x => B (τ x) y))
    (hωM : letI : MeasurableSpace (Quaternion ℝ) := borel (Quaternion ℝ)
      ∀ y, Measurable (fun x => B (ω x) y))
    (hτP : ∀ y, (∫⁻ x, ENNReal.ofReal (‖B (τ x) y‖^2) ∂μ) = ENNReal.ofReal (‖y‖^2))
    (hωP : ∀ y, (∫⁻ x, ENNReal.ofReal (‖B (ω x) y‖^2) ∂ν) = ENNReal.ofReal (‖y‖^2))
    (hτ : ∀ x, ‖τ x‖ ≤ 1) (hω : ∀ x, ‖ω x‖ ≤ 1)
    (x : Q) (hx : x ≠ 0) (hxτ : ∀ i, B (τ i) x ≠ 0) (hxω : ∀ j, B (ω j) x ≠ 0) :
    let y := normalized x
    let a := fun i => ‖B (τ i) y‖
    let b := fun j => ‖B (ω j) y‖
    let c := sSup (Set.range (fun i : Ω × Δ => ‖B (τ i.1) (ω i.2)‖))
    ENNReal.ofReal (-2*Real.log c) ≤
      (∫⁻ i, ENNReal.ofReal (-(a i)^2 * Real.log ((a i)^2)) ∂μ) +
      (∫⁻ j, ENNReal.ofReal (-(b j)^2 * Real.log ((b j)^2)) ∂ν) ∧
    0 ≤ -2*Real.log c := by
  let y := normalized x
  let a := fun i => ‖B (τ i) y‖
  let b := fun j => ‖B (ω j) y‖
  let c := sSup (Set.range (fun i : Ω × Δ => ‖B (τ i.1) (ω i.2)‖))
  let Hτ := ∫⁻ i, ENNReal.ofReal (-(a i)^2 * Real.log ((a i)^2)) ∂μ
  let Hω := ∫⁻ j, ENNReal.ofReal (-(b j)^2 * Real.log ((b j)^2)) ∂ν
  change ENNReal.ofReal (-2*Real.log c) ≤ Hτ+Hω ∧ 0 ≤ -2*Real.log c
  obtain ⟨hc0,hc1⟩ := overlap_bounds h τ ω hτ hω
  refine ⟨?_,neg_log_nonneg hc0 hc1⟩
  by_cases hcz : c=0
  · simp [hcz]
  by_cases hfτ : Hτ=∞
  · simp [hfτ]
  by_cases hfω : Hω=∞
  · simp [hfω]
  have hy : ‖y‖=1 := normalized_norm h x hx
  have ha (i : Ω) : 0<a i := normalized_amplitude_pos h x (τ i) hx (hxτ i)
  have hb (j : Δ) : 0<b j := normalized_amplitude_pos h x (ω j) hx (hxω j)
  have ha1 (i : Ω) : a i≤1 := amplitude_le_one h y (τ i) hy (hτ i)
  have hb1 (j : Δ) : b j≤1 := amplitude_le_one h y (ω j) hy (hω j)
  have hya (i : Ω) : B (τ i) y≠0 := norm_pos_iff.mp (ha i)
  have hyb (j : Δ) : B (ω j) y≠0 := norm_pos_iff.mp (hb j)
  let _ : MeasurableSpace (Quaternion ℝ) := borel (Quaternion ℝ)
  let _ : BorelSpace (Quaternion ℝ) := ⟨rfl⟩
  have haM : Measurable a := continuous_norm.measurable.comp (hτM y)
  have hbM : Measurable b := continuous_norm.measurable.comp (hωM y)
  have haF : (∫⁻ i, ENNReal.ofReal ((a i)^2) ∂μ)≠∞ := (hτP y).trans_ne ENNReal.ofReal_ne_top
  have hbF : (∫⁻ j, ENNReal.ofReal ((b j)^2) ∂ν)≠∞ := (hωP y).trans_ne ENNReal.ofReal_ne_top
  have haL := memLp_of_sq_integral a haM haF
  have hbL := memLp_of_sq_integral b hbM hbF
  have haI := entropy_half_finite μ a haM ha ha1 hfτ
  have hbI := entropy_half_finite ν b hbM hb hb1 hfω
  let _ : InnerProductSpace ℝ Q := realHilbert h
  obtain ⟨A,hA,hAf,hAN⟩ := exists_adjusted_analysis h μ τ y hτM hτP hya
  obtain ⟨D,hD,hDf,hDN⟩ := exists_adjusted_analysis h ν ω y hωM hωP hyb
  let u := fun i => adjusted (B:=B) y (τ i)
  let v := fun j => adjusted (B:=B) y (ω j)
  have hAx : A y=haL.toLp a := by
    apply Lp.ext
    filter_upwards [hAf y,haL.coeFn_toLp] with i h₁ h₂
    rw [h₁,h₂,adjusted_inner h y (τ i) (hya i)]
  have hDx : D y=hbL.toLp b := by
    apply Lp.ext
    filter_upwards [hDf y,hbL.coeFn_toLp] with j h₁ h₂
    rw [h₁,h₂,adjusted_inner h y (ω j) (hyb j)]
  have haN : ‖haL.toLp a‖=1 := by rw [←hAx,hAN,hy]
  have hbN : ‖hbL.toLp b‖=1 := by rw [←hDx,hDN,hy]
  have hov (i : Ω) (j : Δ) : |⟪u i,v j⟫|≤c := by
    change |(B (u i) (v j)).re|≤c
    apply (abs_re_le_norm _).trans
    rw [show ‖B (u i) (v j)‖=‖B (τ i) (ω j)‖ from adjusted_pair_norm h y (τ i) (ω j) (hya i) (hyb j)]
    have hbdd : BddAbove (Set.range (fun i : Ω × Δ => ‖B (τ i.1) (ω i.2)‖)) := by
      refine ⟨1,?_⟩
      rintro _ ⟨⟨i',j'⟩,rfl⟩
      exact (cauchy_schwarz h _ _).trans
        (by simpa using mul_le_mul (hτ i') (hω j') (norm_nonneg _) (show (0:ℝ)≤1 by norm_num))
    exact le_csSup hbdd ⟨(i,j),rfl⟩
  have hit := synthesis_entropy A D hA hD y hy a b ha hb ha1 hb1 haM hbM haL hbL hAx hDx
    (hAN.trans hy) (hDN.trans hy) haI hbI c (lt_of_le_of_ne hc0 (Ne.symm hcz)) (by
      intro t ht ht1 hp hq
      exact frame_interpolation A D u v hAf hDf hA hD a b (fun i=>(ha i).le) ha1 haM haL
        (fun j=>(hb j).le) hb1 hbM hbL haN.le hbN.le haF hbF c t hc0 hov ⟨ht.le,ht1⟩ hp hq)
  rw [show Hτ=ENNReal.ofReal (2*(∫ i,entropyHalf (a i) ∂μ)) from entropy_half_eq μ a ha ha1 haI,
      show Hω=ENNReal.ofReal (2*(∫ j,entropyHalf (b j) ∂ν)) from entropy_half_eq ν b hb hb1 hbI]
  rw [←ENNReal.ofReal_add (mul_nonneg (by norm_num) (integral_nonneg fun i=>entropyHalf_nonneg _ (ha i).le (ha1 i)))
    (mul_nonneg (by norm_num) (integral_nonneg fun j=>entropyHalf_nonneg _ (hb j).le (hb1 j)))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end QuaternionEntropy
