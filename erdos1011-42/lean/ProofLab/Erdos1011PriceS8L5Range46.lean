import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range46Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range46Table : List Erdos1011PriceWitness := [
  ⟨46, 2, 8, 6, 32⟩,
  ⟨46, 4, 8, 8, 32⟩,
  ⟨46, 8, 8, 6, 32⟩,
  ⟨46, 10, 6, 8, 48⟩,
  ⟨46, 32, 8, 8, 32⟩,
  ⟨46, 34, 6, 8, 48⟩,
  ⟨46, 36, 6, 8, 48⟩,
  ⟨46, 40, 6, 8, 48⟩,
  ⟨46, 42, 6, 8, 52⟩,
  ⟨47, 1, 6, 4, 36⟩,
  ⟨47, 2, 6, 6, 36⟩,
  ⟨47, 4, 6, 6, 36⟩,
  ⟨47, 5, 6, 6, 56⟩,
  ⟨47, 8, 6, 4, 36⟩,
  ⟨47, 9, 6, 6, 56⟩,
  ⟨47, 10, 6, 6, 56⟩,
  ⟨47, 32, 6, 6, 36⟩,
  ⟨47, 33, 6, 6, 56⟩,
  ⟨47, 34, 4, 8, 56⟩,
  ⟨47, 36, 4, 8, 56⟩,
  ⟨47, 37, 4, 8, 64⟩,
  ⟨47, 40, 6, 6, 56⟩,
  ⟨47, 41, 6, 8, 66⟩,
  ⟨47, 42, 4, 8, 64⟩,
  ⟨48, 16, 10, 8, 18⟩,
  ⟨48, 32, 8, 10, 18⟩,
  ⟨48, 48, 0, 10, 20⟩,
  ⟨49, 1, 8, 8, 26⟩,
  ⟨49, 16, 8, 8, 26⟩,
  ⟨49, 32, 8, 8, 26⟩,
  ⟨49, 33, 6, 10, 36⟩,
  ⟨49, 48, 6, 10, 36⟩,
  ⟨50, 2, 8, 6, 28⟩,
  ⟨50, 16, 8, 6, 28⟩,
  ⟨50, 18, 8, 8, 36⟩,
  ⟨50, 32, 6, 10, 26⟩,
  ⟨50, 34, 6, 10, 34⟩,
  ⟨50, 48, 6, 10, 34⟩,
  ⟨50, 50, 0, 10, 30⟩,
  ⟨51, 1, 8, 8, 32⟩,
  ⟨51, 2, 8, 6, 32⟩,
  ⟨51, 16, 8, 6, 32⟩,
  ⟨51, 18, 6, 8, 48⟩,
  ⟨51, 32, 8, 8, 32⟩,
  ⟨51, 33, 6, 8, 48⟩,
  ⟨51, 34, 6, 8, 48⟩,
  ⟨51, 48, 6, 8, 48⟩,
  ⟨51, 50, 6, 8, 52⟩,
  ⟨52, 4, 8, 6, 28⟩,
  ⟨52, 16, 8, 6, 28⟩,
  ⟨52, 20, 8, 8, 36⟩,
  ⟨52, 32, 6, 10, 26⟩,
  ⟨52, 36, 6, 10, 34⟩,
  ⟨52, 48, 6, 10, 34⟩,
  ⟨52, 52, 0, 10, 30⟩,
  ⟨53, 1, 8, 6, 34⟩,
  ⟨53, 4, 8, 4, 32⟩,
  ⟨53, 5, 8, 6, 50⟩,
  ⟨53, 16, 8, 6, 34⟩,
  ⟨53, 20, 8, 6, 50⟩,
  ⟨53, 32, 6, 8, 32⟩,
  ⟨53, 33, 6, 8, 46⟩,
  ⟨53, 36, 6, 8, 46⟩,
  ⟨53, 37, 6, 8, 50⟩,
  ⟨53, 48, 6, 8, 46⟩,
  ⟨53, 52, 6, 8, 50⟩,
  ⟨54, 2, 8, 6, 34⟩,
  ⟨54, 4, 8, 6, 34⟩,
  ⟨54, 16, 8, 4, 32⟩,
  ⟨54, 18, 8, 6, 50⟩,
  ⟨54, 20, 8, 6, 50⟩,
  ⟨54, 32, 6, 8, 32⟩,
  ⟨54, 34, 6, 8, 46⟩,
  ⟨54, 36, 6, 8, 46⟩,
  ⟨54, 48, 6, 8, 46⟩,
  ⟨54, 50, 6, 8, 50⟩,
  ⟨54, 52, 6, 8, 50⟩]

theorem erdos1011PriceS8L5Range46Keys : erdos1011PriceS8L5Range46Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range46Domain 46 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range46Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range46Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range46 {R J : Nat}
    (hR : 46 ≤ R ∧ R < 55) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range46Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range46Keys erdos1011PriceS8L5Range46Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range46
