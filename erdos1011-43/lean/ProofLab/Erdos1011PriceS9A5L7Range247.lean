import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range247Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range247Table : List Erdos1011PriceWitness := [
  ⟨247, 1, 4, 4, 38⟩,
  ⟨247, 2, 4, 4, 38⟩,
  ⟨247, 4, 4, 2, 38⟩,
  ⟨247, 5, 4, 4, 60⟩,
  ⟨247, 16, 4, 2, 38⟩,
  ⟨247, 17, 4, 4, 60⟩,
  ⟨247, 18, 4, 4, 60⟩,
  ⟨247, 20, 4, 4, 60⟩,
  ⟨247, 21, 4, 6, 76⟩,
  ⟨247, 32, 4, 4, 38⟩,
  ⟨247, 33, 4, 6, 60⟩,
  ⟨247, 34, 4, 6, 60⟩,
  ⟨247, 36, 4, 4, 60⟩,
  ⟨247, 37, 4, 6, 76⟩,
  ⟨247, 64, 4, 4, 38⟩,
  ⟨247, 66, 4, 6, 60⟩,
  ⟨247, 68, 4, 4, 60⟩,
  ⟨247, 80, 4, 4, 60⟩,
  ⟨247, 82, 4, 6, 76⟩,
  ⟨247, 84, 4, 6, 76⟩,
  ⟨247, 128, 4, 4, 38⟩,
  ⟨247, 129, 4, 6, 60⟩,
  ⟨247, 130, 4, 6, 60⟩,
  ⟨247, 132, 4, 4, 60⟩,
  ⟨247, 133, 4, 6, 76⟩,
  ⟨247, 144, 4, 4, 60⟩,
  ⟨247, 145, 4, 6, 76⟩,
  ⟨247, 146, 4, 6, 76⟩,
  ⟨247, 148, 4, 6, 76⟩,
  ⟨247, 149, 4, 8, 88⟩,
  ⟨247, 160, 4, 6, 60⟩,
  ⟨247, 161, 3, 8, 76⟩,
  ⟨247, 162, 3, 8, 74⟩,
  ⟨247, 164, 4, 6, 76⟩,
  ⟨247, 165, 3, 8, 85⟩,
  ⟨247, 192, 4, 6, 60⟩,
  ⟨247, 194, 3, 8, 76⟩,
  ⟨247, 196, 4, 6, 76⟩,
  ⟨247, 208, 4, 6, 76⟩,
  ⟨247, 210, 3, 8, 85⟩,
  ⟨247, 212, 4, 8, 88⟩,
  ⟨248, 8, 6, 6, 36⟩,
  ⟨248, 16, 6, 6, 36⟩,
  ⟨248, 32, 6, 6, 36⟩,
  ⟨248, 40, 6, 8, 56⟩,
  ⟨248, 64, 6, 6, 36⟩,
  ⟨248, 72, 6, 6, 56⟩,
  ⟨248, 80, 6, 8, 56⟩,
  ⟨248, 128, 6, 6, 36⟩,
  ⟨248, 136, 6, 8, 56⟩,
  ⟨248, 144, 6, 8, 56⟩,
  ⟨248, 160, 6, 8, 56⟩,
  ⟨248, 168, 6, 8, 68⟩,
  ⟨248, 192, 6, 8, 56⟩,
  ⟨248, 200, 6, 8, 66⟩,
  ⟨248, 208, 6, 8, 68⟩]

theorem erdos1011PriceS9A5L7Range247Keys : erdos1011PriceS9A5L7Range247Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range247Domain 247 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range247Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range247Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range247 {R J : Nat}
    (hR : 247 ≤ R ∧ R < 249) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range247Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range247Keys erdos1011PriceS9A5L7Range247Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range247
