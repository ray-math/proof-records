import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range117Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range117Table : List Erdos1011PriceWitness := [
  ⟨117, 1, 6, 4, 34⟩,
  ⟨117, 4, 6, 2, 32⟩,
  ⟨117, 5, 6, 4, 52⟩,
  ⟨117, 16, 6, 4, 34⟩,
  ⟨117, 20, 6, 4, 52⟩,
  ⟨117, 32, 6, 6, 34⟩,
  ⟨117, 33, 4, 6, 52⟩,
  ⟨117, 36, 4, 6, 52⟩,
  ⟨117, 37, 4, 6, 60⟩,
  ⟨117, 48, 4, 6, 52⟩,
  ⟨117, 52, 4, 6, 60⟩,
  ⟨117, 64, 6, 6, 34⟩,
  ⟨117, 65, 4, 6, 52⟩,
  ⟨117, 68, 4, 6, 52⟩,
  ⟨117, 69, 4, 6, 60⟩,
  ⟨117, 80, 4, 6, 52⟩,
  ⟨117, 84, 4, 6, 60⟩,
  ⟨117, 96, 4, 8, 46⟩,
  ⟨117, 97, 2, 8, 52⟩,
  ⟨117, 100, 2, 8, 54⟩,
  ⟨117, 101, 2, 8, 54⟩,
  ⟨117, 112, 2, 8, 52⟩,
  ⟨117, 116, 2, 8, 54⟩,
  ⟨118, 2, 6, 4, 34⟩,
  ⟨118, 4, 6, 4, 34⟩,
  ⟨118, 16, 6, 2, 32⟩,
  ⟨118, 18, 6, 4, 52⟩,
  ⟨118, 20, 6, 4, 52⟩,
  ⟨118, 32, 6, 6, 34⟩,
  ⟨118, 34, 4, 6, 52⟩,
  ⟨118, 36, 4, 6, 52⟩,
  ⟨118, 48, 4, 6, 52⟩,
  ⟨118, 50, 4, 6, 60⟩,
  ⟨118, 52, 4, 6, 60⟩,
  ⟨118, 64, 6, 6, 34⟩,
  ⟨118, 66, 4, 6, 52⟩,
  ⟨118, 68, 4, 6, 52⟩,
  ⟨118, 80, 4, 6, 52⟩,
  ⟨118, 82, 4, 6, 60⟩,
  ⟨118, 84, 4, 6, 60⟩,
  ⟨118, 96, 4, 8, 46⟩,
  ⟨118, 98, 2, 8, 52⟩,
  ⟨118, 100, 2, 8, 52⟩,
  ⟨118, 112, 2, 8, 54⟩,
  ⟨118, 114, 2, 8, 54⟩,
  ⟨118, 116, 2, 8, 54⟩,
  ⟨119, 1, 4, 4, 32⟩,
  ⟨119, 2, 4, 4, 32⟩,
  ⟨119, 4, 4, 2, 32⟩,
  ⟨119, 5, 4, 4, 50⟩,
  ⟨119, 16, 4, 2, 32⟩,
  ⟨119, 18, 4, 4, 50⟩,
  ⟨119, 20, 4, 4, 50⟩,
  ⟨119, 32, 4, 4, 32⟩,
  ⟨119, 33, 4, 6, 50⟩,
  ⟨119, 34, 4, 6, 50⟩,
  ⟨119, 36, 4, 4, 50⟩,
  ⟨119, 37, 4, 6, 62⟩,
  ⟨119, 48, 4, 4, 50⟩,
  ⟨119, 50, 4, 6, 62⟩,
  ⟨119, 52, 4, 6, 62⟩,
  ⟨119, 64, 4, 4, 32⟩,
  ⟨119, 65, 4, 6, 50⟩,
  ⟨119, 66, 4, 6, 50⟩,
  ⟨119, 68, 4, 4, 50⟩,
  ⟨119, 69, 4, 6, 62⟩,
  ⟨119, 80, 4, 4, 50⟩,
  ⟨119, 82, 4, 6, 62⟩,
  ⟨119, 84, 4, 6, 62⟩,
  ⟨119, 96, 4, 6, 50⟩,
  ⟨119, 97, 2, 8, 60⟩,
  ⟨119, 98, 2, 8, 60⟩,
  ⟨119, 100, 3, 7, 61⟩,
  ⟨119, 101, 2, 8, 64⟩,
  ⟨119, 112, 3, 7, 61⟩,
  ⟨119, 114, 2, 8, 64⟩,
  ⟨119, 116, 2, 8, 66⟩]

theorem erdos1011PriceS8L5Range117Keys : erdos1011PriceS8L5Range117Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range117Domain 117 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range117Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range117Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range117 {R J : Nat}
    (hR : 117 ≤ R ∧ R < 120) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range117Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range117Keys erdos1011PriceS8L5Range117Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range117
