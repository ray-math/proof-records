import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range439Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range439Table : List Erdos1011PriceWitness := [
  ⟨439, 1, 6, 6, 48⟩,
  ⟨439, 2, 6, 6, 48⟩,
  ⟨439, 4, 6, 4, 48⟩,
  ⟨439, 5, 6, 6, 80⟩,
  ⟨439, 16, 6, 4, 48⟩,
  ⟨439, 17, 6, 6, 80⟩,
  ⟨439, 18, 6, 6, 80⟩,
  ⟨439, 20, 6, 6, 80⟩,
  ⟨439, 21, 4, 8, 100⟩,
  ⟨439, 32, 6, 4, 48⟩,
  ⟨439, 33, 6, 6, 80⟩,
  ⟨439, 34, 6, 6, 80⟩,
  ⟨439, 36, 6, 6, 78⟩,
  ⟨439, 37, 4, 8, 98⟩,
  ⟨439, 128, 6, 4, 48⟩,
  ⟨439, 129, 6, 6, 80⟩,
  ⟨439, 130, 6, 6, 80⟩,
  ⟨439, 132, 6, 6, 78⟩,
  ⟨439, 133, 4, 8, 98⟩,
  ⟨439, 144, 6, 6, 78⟩,
  ⟨439, 145, 4, 8, 98⟩,
  ⟨439, 146, 4, 8, 96⟩,
  ⟨439, 148, 6, 6, 100⟩,
  ⟨439, 149, 4, 8, 108⟩,
  ⟨439, 160, 6, 6, 80⟩,
  ⟨439, 161, 4, 8, 100⟩,
  ⟨439, 162, 4, 8, 98⟩,
  ⟨439, 164, 6, 6, 100⟩,
  ⟨439, 165, 4, 8, 108⟩,
  ⟨439, 256, 6, 6, 48⟩,
  ⟨439, 258, 4, 8, 76⟩,
  ⟨439, 260, 6, 6, 80⟩,
  ⟨439, 272, 6, 6, 80⟩,
  ⟨439, 274, 4, 8, 92⟩,
  ⟨439, 276, 4, 8, 98⟩,
  ⟨439, 288, 6, 6, 80⟩,
  ⟨439, 290, 4, 8, 92⟩,
  ⟨439, 292, 4, 8, 96⟩,
  ⟨440, 8, 8, 8, 42⟩,
  ⟨440, 16, 8, 8, 42⟩,
  ⟨440, 32, 8, 6, 42⟩,
  ⟨440, 40, 8, 8, 66⟩,
  ⟨440, 128, 8, 6, 42⟩,
  ⟨440, 136, 8, 8, 66⟩,
  ⟨440, 144, 6, 8, 66⟩,
  ⟨440, 160, 8, 8, 68⟩,
  ⟨440, 168, 8, 8, 80⟩,
  ⟨440, 256, 8, 8, 42⟩,
  ⟨440, 264, 8, 8, 68⟩,
  ⟨440, 272, 6, 10, 64⟩,
  ⟨440, 288, 8, 8, 66⟩,
  ⟨440, 296, 8, 8, 78⟩,
  ⟨441, 1, 6, 6, 48⟩,
  ⟨441, 8, 6, 6, 48⟩,
  ⟨441, 9, 6, 8, 72⟩,
  ⟨441, 16, 6, 8, 46⟩,
  ⟨441, 17, 6, 8, 72⟩,
  ⟨441, 32, 8, 6, 46⟩,
  ⟨441, 33, 6, 6, 74⟩,
  ⟨441, 40, 6, 6, 74⟩,
  ⟨441, 41, 6, 8, 86⟩,
  ⟨441, 128, 8, 6, 46⟩,
  ⟨441, 129, 6, 6, 74⟩,
  ⟨441, 136, 6, 6, 74⟩,
  ⟨441, 137, 6, 8, 86⟩,
  ⟨441, 144, 6, 8, 72⟩,
  ⟨441, 145, 6, 8, 88⟩,
  ⟨441, 160, 6, 6, 76⟩,
  ⟨441, 161, 6, 8, 90⟩,
  ⟨441, 168, 6, 8, 90⟩,
  ⟨441, 169, 6, 8, 94⟩,
  ⟨441, 256, 6, 8, 46⟩,
  ⟨441, 264, 6, 8, 72⟩,
  ⟨441, 272, 6, 8, 72⟩,
  ⟨441, 288, 6, 8, 72⟩,
  ⟨441, 296, 6, 8, 88⟩]

theorem erdos1011PriceS10A5L9Range439Keys : erdos1011PriceS10A5L9Range439Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range439Domain 439 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range439Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range439Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range439 {R J : Nat}
    (hR : 439 ≤ R ∧ R < 442) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range439Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range439Keys erdos1011PriceS10A5L9Range439Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range439
