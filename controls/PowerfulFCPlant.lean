import PowerfulFC
/-! PLANTED CONTROL: lines 8 and 12 must fail to compile; the rest (the true restatement) must pass. -/
open Filter Asymptotics Real
open PowerfulNumbersDensity

-- error exponent 1/4 in place of 1/3 (false: the second term B x^{1/3} has B ≠ 0)
theorem plant1 : (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2)) =O[atTop] fun x => x ^ ((1 : ℝ) / 4) :=
  asymptotic_erdos_szekeres

-- B in place of A
theorem plant2 : (fun x : ℝ => (Q x : ℝ) - B * x ^ ((1 : ℝ) / 2)) =O[atTop] fun x => x ^ ((1 : ℝ) / 3) :=
  asymptotic_erdos_szekeres

theorem true_restated : (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2)) =O[atTop] fun x => x ^ ((1 : ℝ) / 3) :=
  asymptotic_erdos_szekeres
