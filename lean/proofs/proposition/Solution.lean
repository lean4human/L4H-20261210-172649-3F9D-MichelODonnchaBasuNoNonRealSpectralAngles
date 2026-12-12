import Target

open scoped Function

private theorem Michel.cycle_of_predecessors {N : ℕ} (arc : Fin N → Fin N → Prop)
    {S : Set (Fin N)} (x : S) (predecessor : S → S)
    (hArc : ∀ v, arc (predecessor v).val v.val)
    (hNe : ∀ v, predecessor v ≠ v) :
    MichelNoAngle.hasCycleOfLengthAtLeastTwo arc := by
  obtain ⟨a, b, hab, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => predecessor^[i] x)
  have hasPeriodic : ∃ v : S, v ∈ Function.periodicPts predecessor := by
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heq.symm (by omega)
    refine ⟨predecessor^[a] x, Function.mk_mem_periodicPts (by omega : 0 < b - a) ?_⟩
    change predecessor^[b - a] (predecessor^[a] x) = _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, ← heq]
  obtain ⟨v, hv⟩ := hasPeriodic
  let p := Function.minimalPeriod predecessor v
  have hp0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hv
  have hp : 2 ≤ p := by
    by_contra h
    have one : p = 1 := by omega
    have fix := Function.isPeriodicPt_minimalPeriod predecessor v
    change predecessor^[p] v = v at fix
    rw [one, Function.iterate_one] at fix
    exact hNe v fix
  obtain ⟨k, hkp⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have period : predecessor^[k + 2] v = v := by
    rw [← hkp]
    exact Function.isPeriodicPt_minimalPeriod predecessor v
  let vertex (i : Fin (k + 2)) : Fin N :=
    (predecessor^[k + 1 - i.val] v).val
  refine ⟨k, vertex, ?_, ?_⟩
  · intro i j h
    have eq : predecessor^[k + 1 - i.val] v = predecessor^[k + 1 - j.val] v :=
      Subtype.ext h
    have := Function.iterate_injOn_Iio_minimalPeriod
      (f := predecessor) (x := v)
      (show k + 1 - i.val < p by omega)
      (show k + 1 - j.val < p by omega) eq
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  · intro i
    by_cases hi : i.val + 1 < k + 2
    · have hindex : k + 1 - i.val = (k + 1 - (i.val + 1)) + 1 := by omega
      simp only [vertex, Nat.mod_eq_of_lt hi]
      rw [hindex, Function.iterate_succ_apply']
      exact hArc _
    · have last : i.val = k + 1 := by omega
      simp only [vertex, last, Nat.sub_self, Function.iterate_zero_apply]
      rw [show k + 1 + 1 = k + 2 by omega, Nat.mod_self, Nat.sub_zero]
      have edge := hArc (predecessor^[k + 1] v)
      rw [← Function.iterate_succ_apply' predecessor (k + 1) v, period] at edge
      exact edge

private theorem Michel.cycle_of_angle {N : ℕ} {arc : Fin N → Fin N → Prop}
    {θ : ℝ} (hθ : θ ∈ MichelNoAngle.attainableAngles arc) :
    MichelNoAngle.hasCycleOfLengthAtLeastTwo arc := by
  classical
  obtain ⟨hpos, hlt, A, hA, hspectrum⟩ := hθ
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : 0 < z.im := by
    change 0 < (Complex.exp ((θ : ℂ) * Complex.I)).im
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have heigen : Module.End.HasEigenvalue (A.map (fun x : ℝ => (x : ℂ))).toLin' z := by
    apply Module.End.HasEigenvalue.of_mem_spectrum
    simpa using hspectrum
  obtain ⟨v, hv⟩ := heigen.exists_hasEigenvector
  have hRow (i : Fin N) :
      (∑ j, (A i j : ℂ) * v j) = z * v i := by
    have h := congrFun hv.apply_eq_smul i
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using h
  let S : Set (Fin N) := {i | v i ≠ 0}
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv.2 (funext h)
  have incoming (i : S) : ∃ j : S, j ≠ i ∧ arc j.val i.val := by
    by_contra h
    have hsingle : (∑ j, (A i.val j : ℂ) * v j) = (A i.val i.val : ℂ) * v i.val := by
      apply Finset.sum_eq_single i.val
      · intro j _ hj
        by_cases hvj : v j = 0
        · simp [hvj]
        · have ha : ¬ arc j i.val := fun ha => h ⟨⟨j, hvj⟩, fun e => hj (congrArg Subtype.val e), ha⟩
          simp [hA _ _ ha]
      · simp
    have heq := (hRow i.val).symm.trans hsingle
    have hd : z = (A i.val i.val : ℂ) := mul_right_cancel₀ i.property heq
    have him := congrArg Complex.im hd
    rw [Complex.ofReal_im] at him
    linarith
  exact Michel.cycle_of_predecessors arc ⟨i, hi⟩
    (fun j => (incoming j).choose) (fun j => (incoming j).choose_spec.2)
    (fun j => (incoming j).choose_spec.1)

private def Michel.next {k : ℕ} (i : Fin (k + 2)) : Fin (k + 2) :=
  ⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩

private def Michel.prev {k : ℕ} (i : Fin (k + 2)) : Fin (k + 2) :=
  if h : i.val = 0 then ⟨k + 1, by omega⟩ else ⟨i.val - 1, by have := i.isLt; omega⟩

private theorem Michel.next_prev {k : ℕ} (i : Fin (k + 2)) :
    Michel.next (Michel.prev i) = i := by
  apply Fin.ext
  have hi := i.isLt
  unfold Michel.prev
  split_ifs with h
  · change (k + 1 + 1) % (k + 2) = i.val
    change (k + 2) % (k + 2) = i.val
    rw [Nat.mod_self, h]
  · change (i.val - 1 + 1) % (k + 2) = i.val
    rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

private theorem Michel.angle_of_cycle {N : ℕ} {arc : Fin N → Fin N → Prop}
    (h : MichelNoAngle.hasCycleOfLengthAtLeastTwo arc) :
    (MichelNoAngle.attainableAngles arc).Nonempty := by
  classical
  obtain ⟨k, vertex, hInj, hEdge⟩ := h
  let θ : ℝ := Real.pi / (k + 2 : ℕ)
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hlen : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < k + 2 by omega)
  have hp : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hlt : θ < Real.pi := div_lt_self Real.pi_pos hlen
  have hz : z ^ (k + 2) = -1 := by
    have hm : ((k + 2 : ℕ) : ℝ) * θ = Real.pi := by
      dsimp [θ]
      field_simp
    change Complex.exp ((θ : ℂ) * Complex.I) ^ (k + 2) = -1
    rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      hm, Complex.exp_pi_mul_I]
  let coefficient (j : Fin (k + 2)) : ℝ := if j.val = 0 then -1 else 1
  let A : Matrix (Fin N) (Fin N) ℝ := fun dst src =>
    if hj : ∃ j, vertex j = dst then
      if src = vertex (Michel.prev hj.choose) then coefficient hj.choose else 0
    else 0
  let v : Fin N → ℂ := fun dst =>
    if hj : ∃ j, vertex j = dst then z ^ (k + 1 - hj.choose.val) else 0
  have chosen (i : Fin (k + 2)) (hi : ∃ j, vertex j = vertex i) : hi.choose = i :=
    hInj hi.choose_spec
  have hA (i : Fin (k + 2)) (src : Fin N) :
      A (vertex i) src = if src = vertex (Michel.prev i) then coefficient i else 0 := by
    simp only [A, dite_eq_left (show ∃ j, vertex j = vertex i from ⟨i, rfl⟩), chosen]
  have hv (i : Fin (k + 2)) : v (vertex i) = z ^ (k + 1 - i.val) := by
    simp only [v, dite_eq_left (show ∃ j, vertex j = vertex i from ⟨i, rfl⟩), chosen]
  refine ⟨θ, hp, hlt, A, ?_, ?_⟩
  · intro src dst hnot
    by_cases hj : ∃ j, vertex j = dst
    · obtain ⟨i, rfl⟩ := hj
      rw [hA]
      apply ite_eq_right
      intro hsrc
      apply hnot
      have ha : arc (vertex (Michel.prev i)) (vertex (Michel.next (Michel.prev i))) :=
        hEdge (Michel.prev i)
      simpa only [hsrc, Michel.next_prev] using ha
    · exact dite_eq_right hj
  · rw [← Matrix.spectrum_toLin']
    apply Module.End.HasEigenvalue.mem_spectrum
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    constructor
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      funext dst
      change (∑ j, (A dst j : ℂ) * v j) = z * v dst
      by_cases hj : ∃ j, vertex j = dst
      · obtain ⟨i, rfl⟩ := hj
        simp only [hA, hv, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hi := i.isLt
        by_cases hi0 : i.val = 0
        · have hc : coefficient i = -1 := by simp only [coefficient, hi0, ite_true]
          have hjprev : (Michel.prev i).val = k + 1 := by simp only [Michel.prev, hi0, dite_true]
          simp only [hc, hjprev, hi0, Nat.sub_self, Nat.sub_zero, pow_zero, mul_one,
            Complex.ofReal_neg, Complex.ofReal_one, ← pow_succ']
          exact hz.symm
        · have hsub : k + 1 - (i.val - 1) = k + 1 - i.val + 1 := by omega
          have hc : coefficient i = 1 := by simp only [coefficient, hi0, ite_false]
          have hjprev : (Michel.prev i).val = i.val - 1 := by simp only [Michel.prev, hi0, dite_false]
          simp only [hc, hjprev, hsub, Complex.ofReal_one, one_mul, pow_succ']
      · simp [A, v, hj]
    · intro hvZero
      let last : Fin (k + 2) := ⟨k + 1, by omega⟩
      have heq := congrFun hvZero (vertex last)
      simp [hv, last] at heq

theorem wishpool_solution : wishpool_target_prop := by
  intro N arc _
  constructor
  · intro hempty hcycle
    obtain ⟨θ, hθ⟩ := Michel.angle_of_cycle hcycle
    rw [hempty] at hθ
    exact hθ
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun _ hθ => h (Michel.cycle_of_angle hθ)
