import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range222Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range222Table : List Erdos1011PriceWitness := [
  ⟨222, 2, 4, 2, 32⟩,
  ⟨222, 4, 4, 4, 32⟩,
  ⟨222, 8, 4, 4, 32⟩,
  ⟨222, 10, 4, 4, 50⟩,
  ⟨222, 16, 4, 2, 32⟩,
  ⟨222, 18, 4, 4, 50⟩,
  ⟨222, 20, 4, 4, 50⟩,
  ⟨222, 64, 4, 4, 32⟩,
  ⟨222, 66, 4, 4, 50⟩,
  ⟨222, 68, 4, 6, 50⟩,
  ⟨222, 72, 4, 6, 50⟩,
  ⟨222, 74, 4, 6, 62⟩,
  ⟨222, 80, 4, 4, 50⟩,
  ⟨222, 82, 4, 6, 62⟩,
  ⟨222, 84, 4, 6, 62⟩,
  ⟨222, 128, 4, 4, 32⟩,
  ⟨222, 130, 4, 4, 50⟩,
  ⟨222, 132, 4, 6, 50⟩,
  ⟨222, 136, 4, 6, 50⟩,
  ⟨222, 138, 4, 6, 62⟩,
  ⟨222, 144, 4, 4, 50⟩,
  ⟨222, 146, 4, 6, 62⟩,
  ⟨222, 148, 4, 6, 62⟩,
  ⟨222, 192, 4, 6, 50⟩,
  ⟨222, 194, 3, 7, 61⟩,
  ⟨222, 196, 2, 8, 60⟩,
  ⟨222, 200, 2, 8, 60⟩,
  ⟨222, 202, 2, 8, 64⟩,
  ⟨222, 208, 3, 7, 61⟩,
  ⟨222, 210, 2, 8, 66⟩,
  ⟨222, 212, 2, 8, 64⟩,
  ⟨223, 1, 3, 3, 28⟩,
  ⟨223, 2, 3, 3, 28⟩,
  ⟨223, 4, 3, 3, 28⟩,
  ⟨223, 5, 3, 5, 46⟩,
  ⟨223, 8, 3, 3, 28⟩,
  ⟨223, 9, 3, 5, 46⟩,
  ⟨223, 10, 3, 5, 46⟩,
  ⟨223, 16, 3, 3, 28⟩,
  ⟨223, 18, 3, 5, 46⟩,
  ⟨223, 20, 3, 5, 46⟩,
  ⟨223, 64, 3, 3, 28⟩,
  ⟨223, 65, 3, 5, 46⟩,
  ⟨223, 66, 3, 5, 46⟩,
  ⟨223, 68, 3, 5, 46⟩,
  ⟨223, 69, 3, 6, 61⟩,
  ⟨223, 72, 3, 5, 46⟩,
  ⟨223, 73, 3, 6, 61⟩,
  ⟨223, 74, 3, 6, 61⟩,
  ⟨223, 80, 3, 5, 46⟩,
  ⟨223, 82, 3, 6, 61⟩,
  ⟨223, 84, 3, 6, 61⟩,
  ⟨223, 128, 3, 3, 28⟩,
  ⟨223, 129, 3, 5, 46⟩,
  ⟨223, 130, 3, 5, 46⟩,
  ⟨223, 132, 3, 5, 46⟩,
  ⟨223, 133, 3, 6, 61⟩,
  ⟨223, 136, 3, 5, 46⟩,
  ⟨223, 137, 3, 6, 61⟩,
  ⟨223, 138, 3, 6, 61⟩,
  ⟨223, 144, 3, 5, 46⟩,
  ⟨223, 146, 3, 6, 61⟩,
  ⟨223, 148, 3, 6, 61⟩,
  ⟨223, 192, 3, 5, 46⟩,
  ⟨223, 193, 2, 6, 62⟩,
  ⟨223, 194, 2, 6, 62⟩,
  ⟨223, 196, 2, 6, 62⟩,
  ⟨223, 197, 2, 8, 68⟩,
  ⟨223, 200, 2, 6, 62⟩,
  ⟨223, 201, 2, 8, 68⟩,
  ⟨223, 202, 2, 8, 68⟩,
  ⟨223, 208, 2, 6, 62⟩,
  ⟨223, 210, 2, 8, 68⟩,
  ⟨223, 212, 2, 8, 68⟩]

theorem erdos1011PriceS8L5Range222Keys : erdos1011PriceS8L5Range222Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range222Domain 222 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range222Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range222Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range222 {R J : Nat}
    (hR : 222 ≤ R ∧ R < 224) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range222Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range222Keys erdos1011PriceS8L5Range222Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range222
