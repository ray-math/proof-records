import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range254Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range254Table : List Erdos1011PriceWitness := [
  ⟨254, 2, 4, 2, 38⟩,
  ⟨254, 4, 4, 4, 38⟩,
  ⟨254, 8, 4, 4, 38⟩,
  ⟨254, 10, 4, 4, 60⟩,
  ⟨254, 16, 4, 4, 38⟩,
  ⟨254, 18, 4, 4, 60⟩,
  ⟨254, 20, 4, 6, 60⟩,
  ⟨254, 32, 4, 4, 38⟩,
  ⟨254, 34, 4, 4, 60⟩,
  ⟨254, 36, 4, 6, 60⟩,
  ⟨254, 40, 4, 6, 60⟩,
  ⟨254, 42, 4, 6, 76⟩,
  ⟨254, 64, 4, 2, 38⟩,
  ⟨254, 66, 4, 4, 60⟩,
  ⟨254, 68, 4, 4, 60⟩,
  ⟨254, 72, 4, 4, 60⟩,
  ⟨254, 74, 4, 6, 76⟩,
  ⟨254, 80, 4, 4, 60⟩,
  ⟨254, 82, 4, 6, 76⟩,
  ⟨254, 84, 4, 6, 76⟩,
  ⟨254, 128, 4, 4, 38⟩,
  ⟨254, 130, 4, 4, 60⟩,
  ⟨254, 132, 4, 6, 60⟩,
  ⟨254, 136, 4, 6, 60⟩,
  ⟨254, 138, 4, 6, 76⟩,
  ⟨254, 144, 4, 6, 60⟩,
  ⟨254, 146, 4, 6, 76⟩,
  ⟨254, 148, 3, 8, 74⟩,
  ⟨254, 160, 4, 6, 60⟩,
  ⟨254, 162, 3, 6, 76⟩,
  ⟨254, 164, 3, 8, 72⟩,
  ⟨254, 168, 3, 8, 74⟩,
  ⟨254, 170, 3, 8, 81⟩,
  ⟨254, 192, 4, 4, 60⟩,
  ⟨254, 194, 4, 6, 76⟩,
  ⟨254, 196, 3, 6, 76⟩,
  ⟨254, 200, 4, 6, 76⟩,
  ⟨254, 202, 4, 8, 86⟩,
  ⟨254, 208, 4, 6, 76⟩,
  ⟨254, 210, 4, 8, 86⟩,
  ⟨254, 212, 3, 8, 81⟩]

theorem erdos1011PriceS9A4L7Range254Keys : erdos1011PriceS9A4L7Range254Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range254Domain 254 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range254Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range254Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range254 {R J : Nat}
    (hR : 254 ≤ R ∧ R < 255) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range254Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range254Keys erdos1011PriceS9A4L7Range254Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range254
