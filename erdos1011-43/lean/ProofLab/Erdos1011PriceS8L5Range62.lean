import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range62Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range62Table : List Erdos1011PriceWitness := [
  ⟨62, 2, 6, 4, 36⟩,
  ⟨62, 4, 6, 6, 36⟩,
  ⟨62, 8, 6, 6, 36⟩,
  ⟨62, 10, 6, 6, 56⟩,
  ⟨62, 16, 6, 4, 36⟩,
  ⟨62, 18, 6, 6, 56⟩,
  ⟨62, 20, 6, 6, 56⟩,
  ⟨62, 32, 6, 6, 36⟩,
  ⟨62, 34, 6, 6, 56⟩,
  ⟨62, 36, 4, 8, 56⟩,
  ⟨62, 40, 4, 8, 56⟩,
  ⟨62, 42, 4, 8, 64⟩,
  ⟨62, 48, 6, 6, 56⟩,
  ⟨62, 50, 6, 8, 66⟩,
  ⟨62, 52, 4, 8, 64⟩,
  ⟨63, 1, 4, 4, 36⟩,
  ⟨63, 2, 4, 4, 36⟩,
  ⟨63, 4, 4, 4, 36⟩,
  ⟨63, 5, 4, 6, 54⟩,
  ⟨63, 8, 4, 4, 36⟩,
  ⟨63, 9, 4, 6, 54⟩,
  ⟨63, 10, 4, 6, 54⟩,
  ⟨63, 16, 4, 4, 36⟩,
  ⟨63, 18, 4, 6, 54⟩,
  ⟨63, 20, 4, 6, 54⟩,
  ⟨63, 32, 4, 4, 36⟩,
  ⟨63, 33, 4, 6, 54⟩,
  ⟨63, 34, 4, 6, 54⟩,
  ⟨63, 36, 4, 6, 54⟩,
  ⟨63, 37, 4, 8, 68⟩,
  ⟨63, 40, 4, 6, 54⟩,
  ⟨63, 41, 4, 8, 68⟩,
  ⟨63, 42, 4, 8, 68⟩,
  ⟨63, 48, 4, 6, 54⟩,
  ⟨63, 50, 4, 8, 68⟩,
  ⟨63, 52, 4, 8, 68⟩,
  ⟨64, 64, 0, 10, 10⟩,
  ⟨65, 1, 10, 8, 18⟩,
  ⟨65, 64, 8, 10, 18⟩,
  ⟨65, 65, 0, 10, 20⟩,
  ⟨66, 2, 10, 8, 18⟩,
  ⟨66, 64, 8, 10, 18⟩,
  ⟨66, 66, 0, 10, 20⟩,
  ⟨67, 1, 8, 8, 26⟩,
  ⟨67, 2, 8, 8, 26⟩,
  ⟨67, 64, 8, 8, 26⟩,
  ⟨67, 65, 6, 10, 36⟩,
  ⟨67, 66, 6, 10, 36⟩,
  ⟨68, 4, 10, 8, 18⟩,
  ⟨68, 64, 8, 10, 18⟩,
  ⟨68, 68, 0, 10, 20⟩,
  ⟨69, 1, 8, 6, 28⟩,
  ⟨69, 4, 8, 6, 28⟩,
  ⟨69, 5, 8, 8, 36⟩,
  ⟨69, 64, 6, 10, 26⟩,
  ⟨69, 65, 6, 10, 34⟩,
  ⟨69, 68, 6, 10, 34⟩,
  ⟨69, 69, 0, 10, 30⟩,
  ⟨70, 2, 8, 8, 26⟩,
  ⟨70, 4, 8, 8, 26⟩,
  ⟨70, 64, 8, 8, 26⟩,
  ⟨70, 66, 6, 10, 36⟩,
  ⟨70, 68, 6, 10, 36⟩,
  ⟨71, 1, 8, 6, 32⟩,
  ⟨71, 2, 8, 8, 32⟩,
  ⟨71, 4, 8, 6, 32⟩,
  ⟨71, 5, 6, 8, 48⟩,
  ⟨71, 64, 8, 8, 32⟩,
  ⟨71, 65, 6, 8, 48⟩,
  ⟨71, 66, 6, 8, 48⟩,
  ⟨71, 68, 6, 8, 48⟩,
  ⟨71, 69, 6, 8, 52⟩,
  ⟨72, 8, 10, 8, 18⟩,
  ⟨72, 64, 8, 10, 18⟩,
  ⟨72, 72, 0, 10, 20⟩]

theorem erdos1011PriceS8L5Range62Keys : erdos1011PriceS8L5Range62Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range62Domain 62 11 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range62Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range62Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range62 {R J : Nat}
    (hR : 62 ≤ R ∧ R < 73) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range62Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range62Keys erdos1011PriceS8L5Range62Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range62
