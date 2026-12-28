import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange145Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange145Table : List Erdos1011PriceWitness := [
  ⟨145, 1, 10, 10, 34⟩,
  ⟨145, 16, 10, 10, 34⟩,
  ⟨145, 17, 10, 10, 44⟩,
  ⟨145, 128, 10, 12, 32⟩,
  ⟨145, 129, 8, 12, 44⟩,
  ⟨145, 144, 8, 12, 44⟩,
  ⟨145, 145, 0, 12, 36⟩,
  ⟨146, 2, 10, 10, 34⟩,
  ⟨146, 16, 10, 10, 34⟩,
  ⟨146, 18, 10, 10, 44⟩,
  ⟨146, 128, 10, 12, 32⟩,
  ⟨146, 130, 8, 12, 44⟩,
  ⟨146, 144, 8, 12, 44⟩,
  ⟨146, 146, 0, 12, 36⟩,
  ⟨147, 1, 10, 10, 40⟩,
  ⟨147, 2, 10, 10, 40⟩,
  ⟨147, 16, 10, 8, 40⟩,
  ⟨147, 17, 10, 10, 60⟩,
  ⟨147, 18, 10, 10, 60⟩,
  ⟨147, 128, 10, 10, 40⟩,
  ⟨147, 129, 8, 10, 62⟩,
  ⟨147, 130, 8, 10, 62⟩,
  ⟨147, 144, 8, 10, 62⟩,
  ⟨147, 145, 8, 12, 64⟩,
  ⟨147, 146, 8, 12, 64⟩,
  ⟨148, 4, 10, 8, 36⟩,
  ⟨148, 16, 10, 8, 36⟩,
  ⟨148, 20, 10, 10, 46⟩,
  ⟨148, 128, 8, 12, 32⟩,
  ⟨148, 132, 8, 12, 42⟩,
  ⟨148, 144, 8, 12, 42⟩,
  ⟨148, 148, 0, 12, 36⟩,
  ⟨149, 1, 10, 8, 44⟩,
  ⟨149, 4, 10, 8, 42⟩,
  ⟨149, 5, 10, 8, 64⟩,
  ⟨149, 16, 10, 8, 44⟩,
  ⟨149, 17, 10, 8, 64⟩,
  ⟨149, 20, 10, 8, 64⟩,
  ⟨149, 21, 10, 10, 64⟩,
  ⟨149, 128, 8, 12, 40⟩,
  ⟨149, 129, 8, 12, 58⟩,
  ⟨149, 132, 8, 10, 60⟩,
  ⟨149, 133, 8, 12, 62⟩,
  ⟨149, 144, 8, 12, 58⟩,
  ⟨149, 145, 6, 12, 58⟩,
  ⟨149, 148, 8, 12, 62⟩,
  ⟨149, 149, 0, 12, 48⟩,
  ⟨150, 2, 10, 10, 42⟩,
  ⟨150, 4, 10, 8, 42⟩,
  ⟨150, 16, 10, 8, 40⟩,
  ⟨150, 18, 10, 10, 62⟩,
  ⟨150, 20, 10, 10, 62⟩,
  ⟨150, 128, 8, 10, 42⟩,
  ⟨150, 130, 8, 12, 58⟩,
  ⟨150, 132, 8, 10, 60⟩,
  ⟨150, 144, 8, 10, 60⟩,
  ⟨150, 146, 8, 12, 62⟩,
  ⟨150, 148, 8, 12, 64⟩,
  ⟨151, 1, 8, 8, 50⟩,
  ⟨151, 2, 8, 10, 48⟩,
  ⟨151, 4, 10, 8, 48⟩,
  ⟨151, 5, 8, 8, 76⟩,
  ⟨151, 16, 10, 6, 48⟩,
  ⟨151, 17, 8, 8, 74⟩,
  ⟨151, 18, 8, 10, 74⟩,
  ⟨151, 20, 8, 8, 76⟩,
  ⟨151, 21, 8, 10, 86⟩,
  ⟨151, 128, 8, 10, 48⟩,
  ⟨151, 129, 8, 10, 74⟩,
  ⟨151, 130, 8, 10, 74⟩,
  ⟨151, 132, 8, 10, 74⟩,
  ⟨151, 133, 8, 10, 86⟩,
  ⟨151, 144, 8, 10, 74⟩,
  ⟨151, 145, 8, 10, 84⟩,
  ⟨151, 146, 8, 10, 86⟩,
  ⟨151, 148, 8, 10, 86⟩,
  ⟨151, 149, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange145Keys : erdos1011PriceS10A6L7EdgeRange145Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange145Domain 145 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange145Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange145Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange145 {R J : Nat}
    (hR : 145 ≤ R ∧ R < 152) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange145Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange145Keys erdos1011PriceS10A6L7EdgeRange145Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange145
