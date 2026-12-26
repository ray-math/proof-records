import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range253Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range253Table : List Erdos1011PriceWitness := [
  ⟨253, 1, 4, 2, 38⟩,
  ⟨253, 4, 4, 2, 38⟩,
  ⟨253, 5, 4, 4, 60⟩,
  ⟨253, 8, 4, 4, 38⟩,
  ⟨253, 9, 4, 4, 60⟩,
  ⟨253, 16, 4, 4, 38⟩,
  ⟨253, 17, 4, 4, 60⟩,
  ⟨253, 20, 4, 4, 60⟩,
  ⟨253, 21, 4, 6, 76⟩,
  ⟨253, 32, 4, 4, 38⟩,
  ⟨253, 33, 4, 4, 60⟩,
  ⟨253, 36, 4, 4, 60⟩,
  ⟨253, 37, 4, 6, 76⟩,
  ⟨253, 40, 4, 6, 60⟩,
  ⟨253, 41, 4, 6, 76⟩,
  ⟨253, 64, 4, 4, 38⟩,
  ⟨253, 68, 4, 4, 60⟩,
  ⟨253, 72, 4, 6, 60⟩,
  ⟨253, 80, 4, 6, 60⟩,
  ⟨253, 84, 4, 6, 76⟩,
  ⟨253, 128, 4, 4, 38⟩,
  ⟨253, 129, 4, 4, 60⟩,
  ⟨253, 132, 4, 4, 60⟩,
  ⟨253, 133, 4, 6, 76⟩,
  ⟨253, 136, 4, 6, 60⟩,
  ⟨253, 137, 4, 6, 76⟩,
  ⟨253, 144, 4, 6, 60⟩,
  ⟨253, 145, 4, 6, 76⟩,
  ⟨253, 148, 4, 6, 76⟩,
  ⟨253, 149, 4, 8, 88⟩,
  ⟨253, 160, 4, 6, 60⟩,
  ⟨253, 161, 4, 6, 76⟩,
  ⟨253, 164, 4, 6, 76⟩,
  ⟨253, 165, 4, 8, 88⟩,
  ⟨253, 168, 3, 8, 76⟩,
  ⟨253, 169, 3, 8, 85⟩,
  ⟨253, 192, 4, 6, 60⟩,
  ⟨253, 196, 4, 6, 76⟩,
  ⟨253, 200, 3, 8, 74⟩,
  ⟨253, 208, 3, 8, 76⟩,
  ⟨253, 212, 3, 8, 85⟩]

theorem erdos1011PriceS9A5L7Range253Keys : erdos1011PriceS9A5L7Range253Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range253Domain 253 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range253Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range253Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range253 {R J : Nat}
    (hR : 253 ≤ R ∧ R < 254) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range253Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range253Keys erdos1011PriceS9A5L7Range253Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range253
