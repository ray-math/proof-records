import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range189Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range189Table : List Erdos1011PriceWitness := [
  ⟨189, 1, 4, 2, 32⟩,
  ⟨189, 4, 4, 2, 32⟩,
  ⟨189, 5, 4, 4, 50⟩,
  ⟨189, 8, 4, 4, 32⟩,
  ⟨189, 9, 4, 4, 50⟩,
  ⟨189, 16, 4, 4, 32⟩,
  ⟨189, 20, 4, 4, 50⟩,
  ⟨189, 32, 4, 4, 32⟩,
  ⟨189, 33, 4, 4, 50⟩,
  ⟨189, 36, 4, 4, 50⟩,
  ⟨189, 37, 4, 6, 62⟩,
  ⟨189, 40, 4, 6, 50⟩,
  ⟨189, 41, 4, 6, 62⟩,
  ⟨189, 48, 4, 6, 50⟩,
  ⟨189, 52, 4, 6, 62⟩,
  ⟨189, 128, 4, 4, 32⟩,
  ⟨189, 129, 4, 4, 50⟩,
  ⟨189, 132, 4, 4, 50⟩,
  ⟨189, 133, 4, 6, 62⟩,
  ⟨189, 136, 4, 6, 50⟩,
  ⟨189, 137, 4, 6, 62⟩,
  ⟨189, 144, 4, 6, 50⟩,
  ⟨189, 148, 4, 6, 62⟩,
  ⟨189, 160, 4, 6, 50⟩,
  ⟨189, 161, 3, 7, 61⟩,
  ⟨189, 164, 3, 7, 61⟩,
  ⟨189, 165, 2, 8, 66⟩,
  ⟨189, 168, 2, 8, 60⟩,
  ⟨189, 169, 2, 8, 64⟩,
  ⟨189, 176, 2, 8, 60⟩,
  ⟨189, 180, 2, 8, 64⟩,
  ⟨190, 2, 4, 2, 32⟩,
  ⟨190, 4, 4, 4, 32⟩,
  ⟨190, 8, 4, 4, 32⟩,
  ⟨190, 10, 4, 4, 50⟩,
  ⟨190, 16, 4, 2, 32⟩,
  ⟨190, 18, 4, 4, 50⟩,
  ⟨190, 20, 4, 4, 50⟩,
  ⟨190, 32, 4, 4, 32⟩,
  ⟨190, 34, 4, 4, 50⟩,
  ⟨190, 36, 4, 6, 50⟩,
  ⟨190, 40, 4, 6, 50⟩,
  ⟨190, 42, 4, 6, 62⟩,
  ⟨190, 48, 4, 4, 50⟩,
  ⟨190, 50, 4, 6, 62⟩,
  ⟨190, 52, 4, 6, 62⟩,
  ⟨190, 128, 4, 4, 32⟩,
  ⟨190, 130, 4, 4, 50⟩,
  ⟨190, 132, 4, 6, 50⟩,
  ⟨190, 136, 4, 6, 50⟩,
  ⟨190, 138, 4, 6, 62⟩,
  ⟨190, 144, 4, 4, 50⟩,
  ⟨190, 146, 4, 6, 62⟩,
  ⟨190, 148, 4, 6, 62⟩,
  ⟨190, 160, 4, 6, 50⟩,
  ⟨190, 162, 3, 7, 61⟩,
  ⟨190, 164, 2, 8, 60⟩,
  ⟨190, 168, 2, 8, 60⟩,
  ⟨190, 170, 2, 8, 64⟩,
  ⟨190, 176, 3, 7, 61⟩,
  ⟨190, 178, 2, 8, 66⟩,
  ⟨190, 180, 2, 8, 64⟩]

theorem erdos1011PriceS8L5Range189Keys : erdos1011PriceS8L5Range189Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range189Domain 189 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range189Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range189Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range189 {R J : Nat}
    (hR : 189 ≤ R ∧ R < 191) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range189Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range189Keys erdos1011PriceS8L5Range189Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range189
