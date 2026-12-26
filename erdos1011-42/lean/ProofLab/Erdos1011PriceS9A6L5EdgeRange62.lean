import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange62Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange62Table : List Erdos1011PriceWitness := [
  ⟨62, 2, 8, 6, 46⟩,
  ⟨62, 4, 8, 8, 46⟩,
  ⟨62, 8, 8, 8, 46⟩,
  ⟨62, 10, 8, 8, 72⟩,
  ⟨62, 16, 8, 6, 46⟩,
  ⟨62, 18, 8, 8, 72⟩,
  ⟨62, 20, 8, 8, 72⟩,
  ⟨62, 32, 8, 8, 46⟩,
  ⟨62, 34, 8, 8, 72⟩,
  ⟨62, 36, 8, 10, 72⟩,
  ⟨62, 40, 8, 10, 72⟩,
  ⟨62, 42, 6, 10, 84⟩,
  ⟨62, 48, 8, 8, 72⟩,
  ⟨62, 50, 8, 10, 84⟩,
  ⟨62, 52, 6, 10, 84⟩,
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
  ⟨63, 37, 6, 10, 92⟩,
  ⟨63, 40, 6, 8, 74⟩,
  ⟨63, 41, 6, 10, 92⟩,
  ⟨63, 42, 6, 10, 92⟩,
  ⟨63, 48, 6, 8, 74⟩,
  ⟨63, 50, 6, 10, 92⟩,
  ⟨63, 52, 6, 10, 92⟩,
  ⟨64, 64, 0, 12, 12⟩,
  ⟨65, 1, 10, 10, 26⟩,
  ⟨65, 64, 10, 12, 22⟩,
  ⟨65, 65, 0, 12, 24⟩,
  ⟨66, 2, 10, 10, 26⟩,
  ⟨66, 64, 10, 12, 22⟩,
  ⟨66, 66, 0, 12, 24⟩,
  ⟨67, 1, 10, 10, 32⟩,
  ⟨67, 2, 10, 10, 32⟩,
  ⟨67, 64, 10, 10, 32⟩,
  ⟨67, 65, 8, 12, 44⟩,
  ⟨67, 66, 8, 12, 44⟩,
  ⟨68, 4, 10, 10, 26⟩,
  ⟨68, 64, 10, 12, 22⟩,
  ⟨68, 68, 0, 12, 24⟩,
  ⟨69, 1, 10, 8, 34⟩,
  ⟨69, 4, 10, 8, 34⟩,
  ⟨69, 5, 10, 10, 44⟩,
  ⟨69, 64, 8, 12, 32⟩,
  ⟨69, 65, 8, 12, 42⟩,
  ⟨69, 68, 8, 12, 42⟩,
  ⟨69, 69, 0, 12, 36⟩,
  ⟨70, 2, 10, 10, 32⟩,
  ⟨70, 4, 10, 10, 32⟩,
  ⟨70, 64, 10, 10, 32⟩,
  ⟨70, 66, 8, 12, 44⟩,
  ⟨70, 68, 8, 12, 44⟩,
  ⟨71, 1, 10, 8, 40⟩,
  ⟨71, 2, 10, 10, 40⟩,
  ⟨71, 4, 10, 8, 40⟩,
  ⟨71, 5, 8, 10, 60⟩,
  ⟨71, 64, 10, 10, 40⟩,
  ⟨71, 65, 8, 10, 60⟩,
  ⟨71, 66, 8, 10, 60⟩,
  ⟨71, 68, 8, 10, 60⟩,
  ⟨71, 69, 8, 10, 64⟩,
  ⟨72, 8, 10, 10, 26⟩,
  ⟨72, 64, 10, 12, 22⟩,
  ⟨72, 72, 0, 12, 24⟩]

theorem erdos1011PriceS9A6L5EdgeRange62Keys : erdos1011PriceS9A6L5EdgeRange62Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange62Domain 62 11 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange62Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange62Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange62 {R J : Nat}
    (hR : 62 ≤ R ∧ R < 73) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange62Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange62Keys erdos1011PriceS9A6L5EdgeRange62Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange62
