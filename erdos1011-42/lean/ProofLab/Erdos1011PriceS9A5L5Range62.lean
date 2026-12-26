import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range62Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range62Table : List Erdos1011PriceWitness := [
  ⟨62, 2, 8, 6, 46⟩,
  ⟨62, 4, 8, 8, 46⟩,
  ⟨62, 8, 8, 8, 46⟩,
  ⟨62, 10, 8, 8, 72⟩,
  ⟨62, 16, 8, 6, 46⟩,
  ⟨62, 18, 8, 8, 72⟩,
  ⟨62, 20, 8, 8, 72⟩,
  ⟨62, 32, 8, 8, 46⟩,
  ⟨62, 34, 8, 8, 72⟩,
  ⟨62, 36, 8, 10, 70⟩,
  ⟨62, 40, 8, 10, 70⟩,
  ⟨62, 42, 6, 10, 80⟩,
  ⟨62, 48, 8, 8, 72⟩,
  ⟨62, 50, 8, 10, 82⟩,
  ⟨62, 52, 6, 10, 80⟩,
  ⟨63, 1, 6, 6, 48⟩,
  ⟨63, 2, 6, 6, 48⟩,
  ⟨63, 4, 6, 6, 48⟩,
  ⟨63, 5, 6, 8, 74⟩,
  ⟨63, 8, 6, 6, 48⟩,
  ⟨63, 9, 6, 8, 74⟩,
  ⟨63, 10, 6, 8, 74⟩,
  ⟨63, 16, 6, 6, 48⟩,
  ⟨63, 18, 6, 8, 74⟩,
  ⟨63, 20, 6, 8, 74⟩,
  ⟨63, 32, 6, 6, 48⟩,
  ⟨63, 33, 6, 8, 74⟩,
  ⟨63, 34, 6, 8, 74⟩,
  ⟨63, 36, 6, 8, 74⟩,
  ⟨63, 37, 6, 10, 90⟩,
  ⟨63, 40, 6, 8, 74⟩,
  ⟨63, 41, 6, 10, 90⟩,
  ⟨63, 42, 6, 10, 90⟩,
  ⟨63, 48, 6, 8, 74⟩,
  ⟨63, 50, 6, 10, 90⟩,
  ⟨63, 52, 6, 10, 90⟩,
  ⟨64, 64, 0, 10, 10⟩,
  ⟨65, 1, 10, 10, 20⟩,
  ⟨65, 64, 10, 10, 20⟩,
  ⟨65, 65, 0, 10, 20⟩,
  ⟨66, 2, 10, 10, 20⟩,
  ⟨66, 64, 10, 10, 20⟩,
  ⟨66, 66, 0, 10, 20⟩,
  ⟨67, 1, 10, 10, 30⟩,
  ⟨67, 2, 10, 10, 30⟩,
  ⟨67, 64, 10, 10, 30⟩,
  ⟨67, 65, 8, 10, 40⟩,
  ⟨67, 66, 8, 10, 40⟩,
  ⟨68, 4, 10, 10, 20⟩,
  ⟨68, 64, 10, 10, 20⟩,
  ⟨68, 68, 0, 10, 20⟩,
  ⟨69, 1, 10, 8, 30⟩,
  ⟨69, 4, 10, 8, 30⟩,
  ⟨69, 5, 10, 10, 40⟩,
  ⟨69, 64, 8, 10, 30⟩,
  ⟨69, 65, 8, 10, 38⟩,
  ⟨69, 68, 8, 10, 38⟩,
  ⟨69, 69, 0, 10, 30⟩,
  ⟨70, 2, 10, 10, 30⟩,
  ⟨70, 4, 10, 10, 30⟩,
  ⟨70, 64, 10, 10, 30⟩,
  ⟨70, 66, 8, 10, 40⟩,
  ⟨70, 68, 8, 10, 40⟩,
  ⟨71, 1, 10, 8, 40⟩,
  ⟨71, 2, 10, 10, 40⟩,
  ⟨71, 4, 10, 8, 40⟩,
  ⟨71, 5, 8, 10, 60⟩,
  ⟨71, 64, 10, 10, 40⟩,
  ⟨71, 65, 8, 10, 58⟩,
  ⟨71, 66, 8, 10, 56⟩,
  ⟨71, 68, 8, 10, 58⟩,
  ⟨71, 69, 8, 10, 58⟩,
  ⟨72, 8, 10, 10, 20⟩,
  ⟨72, 64, 10, 10, 20⟩,
  ⟨72, 72, 0, 10, 20⟩]

theorem erdos1011PriceS9A5L5Range62Keys : erdos1011PriceS9A5L5Range62Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range62Domain 62 11 := by decide +kernel

theorem erdos1011PriceS9A5L5Range62Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range62Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range62 {R J : Nat}
    (hR : 62 ≤ R ∧ R < 73) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range62Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range62Keys erdos1011PriceS9A5L5Range62Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range62
