import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange202Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange202Table : List Erdos1011PriceWitness := [
  ⟨202, 2, 10, 8, 42⟩,
  ⟨202, 8, 10, 8, 44⟩,
  ⟨202, 10, 10, 8, 64⟩,
  ⟨202, 64, 10, 8, 44⟩,
  ⟨202, 66, 10, 8, 64⟩,
  ⟨202, 72, 10, 8, 64⟩,
  ⟨202, 74, 10, 10, 64⟩,
  ⟨202, 128, 8, 12, 40⟩,
  ⟨202, 130, 8, 10, 60⟩,
  ⟨202, 136, 8, 12, 58⟩,
  ⟨202, 138, 8, 12, 62⟩,
  ⟨202, 192, 8, 12, 58⟩,
  ⟨202, 194, 8, 12, 62⟩,
  ⟨202, 200, 6, 12, 58⟩,
  ⟨202, 202, 0, 12, 48⟩,
  ⟨203, 1, 8, 10, 48⟩,
  ⟨203, 2, 10, 8, 48⟩,
  ⟨203, 8, 10, 6, 48⟩,
  ⟨203, 9, 8, 10, 74⟩,
  ⟨203, 10, 8, 8, 76⟩,
  ⟨203, 64, 8, 8, 50⟩,
  ⟨203, 66, 8, 8, 76⟩,
  ⟨203, 72, 8, 8, 74⟩,
  ⟨203, 74, 8, 10, 86⟩,
  ⟨203, 128, 8, 10, 48⟩,
  ⟨203, 129, 8, 10, 74⟩,
  ⟨203, 130, 8, 10, 74⟩,
  ⟨203, 136, 8, 10, 74⟩,
  ⟨203, 137, 8, 10, 86⟩,
  ⟨203, 138, 8, 10, 86⟩,
  ⟨203, 192, 8, 10, 74⟩,
  ⟨203, 194, 8, 10, 86⟩,
  ⟨203, 200, 8, 10, 84⟩,
  ⟨203, 202, 8, 10, 84⟩,
  ⟨204, 4, 10, 10, 40⟩,
  ⟨204, 8, 10, 10, 40⟩,
  ⟨204, 64, 10, 8, 40⟩,
  ⟨204, 68, 10, 10, 60⟩,
  ⟨204, 72, 10, 10, 60⟩,
  ⟨204, 128, 10, 10, 40⟩,
  ⟨204, 132, 8, 10, 62⟩,
  ⟨204, 136, 8, 10, 62⟩,
  ⟨204, 192, 8, 10, 62⟩,
  ⟨204, 196, 8, 12, 64⟩,
  ⟨204, 200, 8, 12, 64⟩,
  ⟨205, 1, 8, 8, 48⟩,
  ⟨205, 4, 8, 8, 48⟩,
  ⟨205, 5, 8, 8, 76⟩,
  ⟨205, 8, 8, 8, 48⟩,
  ⟨205, 9, 8, 8, 74⟩,
  ⟨205, 64, 8, 8, 48⟩,
  ⟨205, 68, 8, 8, 74⟩,
  ⟨205, 72, 8, 10, 72⟩,
  ⟨205, 128, 8, 10, 46⟩,
  ⟨205, 129, 8, 10, 72⟩,
  ⟨205, 132, 8, 10, 72⟩,
  ⟨205, 133, 8, 10, 86⟩,
  ⟨205, 136, 8, 10, 72⟩,
  ⟨205, 137, 8, 10, 84⟩,
  ⟨205, 192, 8, 10, 72⟩,
  ⟨205, 196, 8, 10, 84⟩,
  ⟨205, 200, 6, 10, 80⟩]

theorem erdos1011PriceS10A6L7EdgeRange202Keys : erdos1011PriceS10A6L7EdgeRange202Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange202Domain 202 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange202Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange202Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange202 {R J : Nat}
    (hR : 202 ≤ R ∧ R < 206) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange202Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange202Keys erdos1011PriceS10A6L7EdgeRange202Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange202
