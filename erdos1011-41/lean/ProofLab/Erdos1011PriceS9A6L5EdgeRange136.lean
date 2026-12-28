import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange136Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange136Table : List Erdos1011PriceWitness := [
  ⟨136, 8, 10, 10, 26⟩,
  ⟨136, 128, 10, 12, 22⟩,
  ⟨136, 136, 0, 12, 24⟩,
  ⟨137, 1, 10, 8, 34⟩,
  ⟨137, 8, 10, 8, 34⟩,
  ⟨137, 9, 10, 10, 44⟩,
  ⟨137, 128, 8, 12, 32⟩,
  ⟨137, 129, 8, 12, 42⟩,
  ⟨137, 136, 8, 12, 42⟩,
  ⟨137, 137, 0, 12, 36⟩,
  ⟨138, 2, 10, 8, 34⟩,
  ⟨138, 8, 10, 8, 34⟩,
  ⟨138, 10, 10, 10, 44⟩,
  ⟨138, 128, 8, 12, 32⟩,
  ⟨138, 130, 8, 12, 42⟩,
  ⟨138, 136, 8, 12, 42⟩,
  ⟨138, 138, 0, 12, 36⟩,
  ⟨139, 1, 10, 8, 42⟩,
  ⟨139, 2, 10, 8, 42⟩,
  ⟨139, 8, 10, 6, 40⟩,
  ⟨139, 9, 10, 8, 62⟩,
  ⟨139, 10, 10, 8, 62⟩,
  ⟨139, 128, 8, 10, 40⟩,
  ⟨139, 129, 8, 10, 58⟩,
  ⟨139, 130, 8, 10, 58⟩,
  ⟨139, 136, 8, 10, 58⟩,
  ⟨139, 137, 8, 10, 62⟩,
  ⟨139, 138, 8, 10, 62⟩,
  ⟨140, 4, 10, 10, 32⟩,
  ⟨140, 8, 10, 10, 32⟩,
  ⟨140, 128, 10, 10, 32⟩,
  ⟨140, 132, 8, 12, 44⟩,
  ⟨140, 136, 8, 12, 44⟩,
  ⟨141, 1, 10, 6, 40⟩,
  ⟨141, 4, 10, 8, 42⟩,
  ⟨141, 5, 10, 8, 62⟩,
  ⟨141, 8, 10, 8, 42⟩,
  ⟨141, 9, 10, 8, 62⟩,
  ⟨141, 128, 8, 10, 40⟩,
  ⟨141, 129, 8, 10, 58⟩,
  ⟨141, 132, 8, 10, 58⟩,
  ⟨141, 133, 8, 10, 62⟩,
  ⟨141, 136, 8, 10, 58⟩,
  ⟨141, 137, 8, 10, 62⟩,
  ⟨142, 2, 10, 8, 40⟩,
  ⟨142, 4, 10, 10, 40⟩,
  ⟨142, 8, 10, 8, 40⟩,
  ⟨142, 10, 8, 10, 60⟩,
  ⟨142, 128, 10, 10, 40⟩,
  ⟨142, 130, 8, 10, 60⟩,
  ⟨142, 132, 8, 10, 60⟩,
  ⟨142, 136, 8, 10, 60⟩,
  ⟨142, 138, 8, 10, 64⟩,
  ⟨143, 1, 8, 6, 46⟩,
  ⟨143, 2, 8, 8, 46⟩,
  ⟨143, 4, 8, 8, 46⟩,
  ⟨143, 5, 8, 8, 72⟩,
  ⟨143, 8, 8, 6, 46⟩,
  ⟨143, 9, 8, 8, 72⟩,
  ⟨143, 10, 8, 8, 72⟩,
  ⟨143, 128, 8, 8, 46⟩,
  ⟨143, 129, 8, 8, 72⟩,
  ⟨143, 130, 8, 10, 72⟩,
  ⟨143, 132, 8, 10, 72⟩,
  ⟨143, 133, 6, 10, 84⟩,
  ⟨143, 136, 8, 8, 72⟩,
  ⟨143, 137, 8, 10, 84⟩,
  ⟨143, 138, 6, 10, 84⟩,
  ⟨144, 16, 10, 10, 26⟩,
  ⟨144, 128, 10, 12, 22⟩,
  ⟨144, 144, 0, 12, 24⟩,
  ⟨145, 1, 10, 10, 32⟩,
  ⟨145, 16, 10, 10, 32⟩,
  ⟨145, 128, 10, 10, 32⟩,
  ⟨145, 129, 8, 12, 44⟩,
  ⟨145, 144, 8, 12, 44⟩]

theorem erdos1011PriceS9A6L5EdgeRange136Keys : erdos1011PriceS9A6L5EdgeRange136Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange136Domain 136 10 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange136Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange136Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange136 {R J : Nat}
    (hR : 136 ≤ R ∧ R < 146) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange136Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange136Keys erdos1011PriceS9A6L5EdgeRange136Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange136
