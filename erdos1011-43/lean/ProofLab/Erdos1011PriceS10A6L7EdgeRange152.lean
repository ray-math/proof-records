import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange152Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange152Table : List Erdos1011PriceWitness := [
  ⟨152, 8, 10, 10, 32⟩,
  ⟨152, 16, 10, 10, 32⟩,
  ⟨152, 128, 10, 10, 32⟩,
  ⟨152, 136, 10, 12, 44⟩,
  ⟨152, 144, 10, 12, 44⟩,
  ⟨153, 1, 10, 8, 40⟩,
  ⟨153, 8, 10, 10, 40⟩,
  ⟨153, 9, 10, 10, 60⟩,
  ⟨153, 16, 10, 10, 40⟩,
  ⟨153, 17, 10, 10, 60⟩,
  ⟨153, 128, 10, 10, 40⟩,
  ⟨153, 129, 8, 10, 62⟩,
  ⟨153, 136, 8, 10, 62⟩,
  ⟨153, 137, 8, 12, 64⟩,
  ⟨153, 144, 8, 10, 62⟩,
  ⟨153, 145, 8, 12, 64⟩,
  ⟨154, 2, 10, 8, 40⟩,
  ⟨154, 8, 10, 8, 42⟩,
  ⟨154, 10, 10, 10, 62⟩,
  ⟨154, 16, 10, 10, 42⟩,
  ⟨154, 18, 10, 10, 62⟩,
  ⟨154, 128, 8, 10, 42⟩,
  ⟨154, 130, 8, 10, 60⟩,
  ⟨154, 136, 8, 10, 60⟩,
  ⟨154, 138, 8, 12, 64⟩,
  ⟨154, 144, 8, 12, 58⟩,
  ⟨154, 146, 8, 12, 62⟩,
  ⟨155, 1, 8, 8, 48⟩,
  ⟨155, 2, 8, 8, 48⟩,
  ⟨155, 8, 8, 8, 48⟩,
  ⟨155, 9, 8, 8, 74⟩,
  ⟨155, 10, 8, 8, 76⟩,
  ⟨155, 16, 8, 8, 48⟩,
  ⟨155, 17, 8, 10, 72⟩,
  ⟨155, 18, 8, 8, 74⟩,
  ⟨155, 128, 8, 10, 46⟩,
  ⟨155, 129, 8, 10, 72⟩,
  ⟨155, 130, 8, 10, 72⟩,
  ⟨155, 136, 8, 10, 72⟩,
  ⟨155, 137, 8, 10, 84⟩,
  ⟨155, 138, 8, 10, 86⟩,
  ⟨155, 144, 8, 10, 72⟩,
  ⟨155, 145, 6, 10, 80⟩,
  ⟨155, 146, 8, 10, 84⟩,
  ⟨156, 4, 10, 8, 40⟩,
  ⟨156, 8, 10, 10, 40⟩,
  ⟨156, 16, 10, 8, 40⟩,
  ⟨156, 20, 10, 10, 60⟩,
  ⟨156, 128, 10, 10, 40⟩,
  ⟨156, 132, 8, 10, 62⟩,
  ⟨156, 136, 8, 12, 60⟩,
  ⟨156, 144, 8, 10, 62⟩,
  ⟨156, 148, 8, 12, 66⟩,
  ⟨157, 1, 10, 6, 48⟩,
  ⟨157, 4, 10, 8, 48⟩,
  ⟨157, 5, 8, 8, 76⟩,
  ⟨157, 8, 8, 10, 48⟩,
  ⟨157, 9, 8, 10, 74⟩,
  ⟨157, 16, 8, 8, 50⟩,
  ⟨157, 17, 8, 8, 74⟩,
  ⟨157, 20, 8, 8, 76⟩,
  ⟨157, 21, 8, 10, 86⟩,
  ⟨157, 128, 8, 10, 48⟩,
  ⟨157, 129, 8, 10, 74⟩,
  ⟨157, 132, 8, 10, 74⟩,
  ⟨157, 133, 8, 10, 86⟩,
  ⟨157, 136, 8, 10, 74⟩,
  ⟨157, 137, 8, 10, 86⟩,
  ⟨157, 144, 8, 10, 74⟩,
  ⟨157, 145, 8, 10, 84⟩,
  ⟨157, 148, 8, 10, 86⟩,
  ⟨157, 149, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange152Keys : erdos1011PriceS10A6L7EdgeRange152Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange152Domain 152 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange152Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange152Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange152 {R J : Nat}
    (hR : 152 ≤ R ∧ R < 158) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange152Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange152Keys erdos1011PriceS10A6L7EdgeRange152Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange152
