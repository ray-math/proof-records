import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range214Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range214Table : List Erdos1011PriceWitness := [
  ⟨214, 2, 6, 4, 34⟩,
  ⟨214, 4, 6, 4, 34⟩,
  ⟨214, 16, 6, 2, 32⟩,
  ⟨214, 18, 6, 4, 52⟩,
  ⟨214, 20, 6, 4, 52⟩,
  ⟨214, 64, 6, 6, 34⟩,
  ⟨214, 66, 4, 6, 52⟩,
  ⟨214, 68, 4, 6, 52⟩,
  ⟨214, 80, 4, 6, 52⟩,
  ⟨214, 82, 4, 6, 60⟩,
  ⟨214, 84, 4, 6, 60⟩,
  ⟨214, 128, 6, 6, 34⟩,
  ⟨214, 130, 4, 6, 52⟩,
  ⟨214, 132, 4, 6, 52⟩,
  ⟨214, 144, 4, 6, 52⟩,
  ⟨214, 146, 4, 6, 60⟩,
  ⟨214, 148, 4, 6, 60⟩,
  ⟨214, 192, 4, 8, 46⟩,
  ⟨214, 194, 2, 8, 52⟩,
  ⟨214, 196, 2, 8, 52⟩,
  ⟨214, 208, 2, 8, 54⟩,
  ⟨214, 210, 2, 8, 54⟩,
  ⟨214, 212, 2, 8, 54⟩,
  ⟨215, 1, 4, 4, 32⟩,
  ⟨215, 2, 4, 4, 32⟩,
  ⟨215, 4, 4, 2, 32⟩,
  ⟨215, 5, 4, 4, 50⟩,
  ⟨215, 16, 4, 2, 32⟩,
  ⟨215, 18, 4, 4, 50⟩,
  ⟨215, 20, 4, 4, 50⟩,
  ⟨215, 64, 4, 4, 32⟩,
  ⟨215, 65, 4, 6, 50⟩,
  ⟨215, 66, 4, 6, 50⟩,
  ⟨215, 68, 4, 4, 50⟩,
  ⟨215, 69, 4, 6, 62⟩,
  ⟨215, 80, 4, 4, 50⟩,
  ⟨215, 82, 4, 6, 62⟩,
  ⟨215, 84, 4, 6, 62⟩,
  ⟨215, 128, 4, 4, 32⟩,
  ⟨215, 129, 4, 6, 50⟩,
  ⟨215, 130, 4, 6, 50⟩,
  ⟨215, 132, 4, 4, 50⟩,
  ⟨215, 133, 4, 6, 62⟩,
  ⟨215, 144, 4, 4, 50⟩,
  ⟨215, 146, 4, 6, 62⟩,
  ⟨215, 148, 4, 6, 62⟩,
  ⟨215, 192, 4, 6, 50⟩,
  ⟨215, 193, 2, 8, 60⟩,
  ⟨215, 194, 2, 8, 60⟩,
  ⟨215, 196, 3, 7, 61⟩,
  ⟨215, 197, 2, 8, 64⟩,
  ⟨215, 208, 3, 7, 61⟩,
  ⟨215, 210, 2, 8, 64⟩,
  ⟨215, 212, 2, 8, 66⟩,
  ⟨216, 8, 6, 6, 28⟩,
  ⟨216, 16, 6, 6, 28⟩,
  ⟨216, 64, 6, 6, 28⟩,
  ⟨216, 72, 6, 8, 42⟩,
  ⟨216, 80, 6, 8, 42⟩,
  ⟨216, 128, 6, 6, 28⟩,
  ⟨216, 136, 6, 8, 42⟩,
  ⟨216, 144, 6, 8, 42⟩,
  ⟨216, 192, 4, 8, 42⟩,
  ⟨216, 200, 4, 8, 46⟩,
  ⟨216, 208, 4, 8, 46⟩]

theorem erdos1011PriceS8L5Range214Keys : erdos1011PriceS8L5Range214Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range214Domain 214 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range214Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range214Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range214 {R J : Nat}
    (hR : 214 ≤ R ∧ R < 217) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range214Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range214Keys erdos1011PriceS8L5Range214Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range214
