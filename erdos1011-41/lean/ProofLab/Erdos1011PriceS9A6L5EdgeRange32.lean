import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange32Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange32Table : List Erdos1011PriceWitness := [
  ⟨32, 32, 0, 12, 12⟩,
  ⟨33, 1, 10, 10, 26⟩,
  ⟨33, 32, 10, 12, 22⟩,
  ⟨33, 33, 0, 12, 24⟩,
  ⟨34, 2, 10, 10, 26⟩,
  ⟨34, 32, 10, 12, 22⟩,
  ⟨34, 34, 0, 12, 24⟩,
  ⟨35, 1, 10, 10, 32⟩,
  ⟨35, 2, 10, 10, 32⟩,
  ⟨35, 32, 10, 10, 32⟩,
  ⟨35, 33, 8, 12, 44⟩,
  ⟨35, 34, 8, 12, 44⟩,
  ⟨36, 4, 10, 10, 26⟩,
  ⟨36, 32, 10, 12, 22⟩,
  ⟨36, 36, 0, 12, 24⟩,
  ⟨37, 1, 10, 8, 34⟩,
  ⟨37, 4, 10, 8, 34⟩,
  ⟨37, 5, 10, 10, 44⟩,
  ⟨37, 32, 8, 12, 32⟩,
  ⟨37, 33, 8, 12, 42⟩,
  ⟨37, 36, 8, 12, 42⟩,
  ⟨37, 37, 0, 12, 36⟩,
  ⟨38, 2, 10, 10, 32⟩,
  ⟨38, 4, 10, 10, 32⟩,
  ⟨38, 32, 10, 10, 32⟩,
  ⟨38, 34, 8, 12, 44⟩,
  ⟨38, 36, 8, 12, 44⟩,
  ⟨39, 1, 10, 8, 40⟩,
  ⟨39, 2, 10, 10, 40⟩,
  ⟨39, 4, 10, 8, 40⟩,
  ⟨39, 5, 8, 10, 60⟩,
  ⟨39, 32, 10, 10, 40⟩,
  ⟨39, 33, 8, 10, 60⟩,
  ⟨39, 34, 8, 10, 60⟩,
  ⟨39, 36, 8, 10, 60⟩,
  ⟨39, 37, 8, 10, 64⟩,
  ⟨40, 8, 10, 10, 26⟩,
  ⟨40, 32, 10, 12, 22⟩,
  ⟨40, 40, 0, 12, 24⟩,
  ⟨41, 1, 10, 8, 34⟩,
  ⟨41, 8, 10, 8, 34⟩,
  ⟨41, 9, 10, 10, 44⟩,
  ⟨41, 32, 8, 12, 32⟩,
  ⟨41, 33, 8, 12, 42⟩,
  ⟨41, 40, 8, 12, 42⟩,
  ⟨41, 41, 0, 12, 36⟩,
  ⟨42, 2, 10, 8, 34⟩,
  ⟨42, 8, 10, 8, 34⟩,
  ⟨42, 10, 10, 10, 44⟩,
  ⟨42, 32, 8, 12, 32⟩,
  ⟨42, 34, 8, 12, 42⟩,
  ⟨42, 40, 8, 12, 42⟩,
  ⟨42, 42, 0, 12, 36⟩,
  ⟨43, 1, 10, 8, 42⟩,
  ⟨43, 2, 10, 8, 42⟩,
  ⟨43, 8, 10, 6, 40⟩,
  ⟨43, 9, 10, 8, 62⟩,
  ⟨43, 10, 10, 8, 62⟩,
  ⟨43, 32, 8, 10, 40⟩,
  ⟨43, 33, 8, 10, 58⟩,
  ⟨43, 34, 8, 10, 58⟩,
  ⟨43, 40, 8, 10, 58⟩,
  ⟨43, 41, 8, 10, 62⟩,
  ⟨43, 42, 8, 10, 62⟩,
  ⟨44, 4, 10, 10, 32⟩,
  ⟨44, 8, 10, 10, 32⟩,
  ⟨44, 32, 10, 10, 32⟩,
  ⟨44, 36, 8, 12, 44⟩,
  ⟨44, 40, 8, 12, 44⟩,
  ⟨45, 1, 10, 6, 40⟩,
  ⟨45, 4, 10, 8, 42⟩,
  ⟨45, 5, 10, 8, 62⟩,
  ⟨45, 8, 10, 8, 42⟩,
  ⟨45, 9, 10, 8, 62⟩,
  ⟨45, 32, 8, 10, 40⟩,
  ⟨45, 33, 8, 10, 58⟩,
  ⟨45, 36, 8, 10, 58⟩,
  ⟨45, 37, 8, 10, 62⟩,
  ⟨45, 40, 8, 10, 58⟩,
  ⟨45, 41, 8, 10, 62⟩]

theorem erdos1011PriceS9A6L5EdgeRange32Keys : erdos1011PriceS9A6L5EdgeRange32Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange32Domain 32 14 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange32Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange32Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange32 {R J : Nat}
    (hR : 32 ≤ R ∧ R < 46) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange32Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange32Keys erdos1011PriceS9A6L5EdgeRange32Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange32
