import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange666Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange666Table : List Erdos1011PriceWitness := [
  ⟨666, 2, 8, 6, 42⟩,
  ⟨666, 8, 8, 6, 44⟩,
  ⟨666, 10, 8, 8, 68⟩,
  ⟨666, 16, 8, 8, 44⟩,
  ⟨666, 18, 8, 8, 68⟩,
  ⟨666, 128, 8, 8, 44⟩,
  ⟨666, 130, 8, 8, 68⟩,
  ⟨666, 136, 8, 8, 70⟩,
  ⟨666, 138, 8, 10, 80⟩,
  ⟨666, 144, 8, 10, 70⟩,
  ⟨666, 146, 8, 10, 80⟩,
  ⟨666, 512, 8, 8, 44⟩,
  ⟨666, 514, 8, 8, 68⟩,
  ⟨666, 520, 8, 8, 70⟩,
  ⟨666, 522, 8, 10, 80⟩,
  ⟨666, 528, 8, 10, 70⟩,
  ⟨666, 530, 8, 10, 80⟩,
  ⟨666, 640, 6, 10, 64⟩,
  ⟨666, 642, 6, 10, 74⟩,
  ⟨666, 648, 6, 10, 74⟩,
  ⟨666, 650, 6, 10, 76⟩,
  ⟨666, 656, 6, 10, 74⟩,
  ⟨666, 658, 6, 10, 74⟩,
  ⟨667, 1, 6, 6, 48⟩,
  ⟨667, 2, 8, 6, 46⟩,
  ⟨667, 8, 8, 6, 46⟩,
  ⟨667, 9, 6, 6, 74⟩,
  ⟨667, 10, 6, 6, 76⟩,
  ⟨667, 16, 6, 6, 48⟩,
  ⟨667, 17, 6, 8, 72⟩,
  ⟨667, 18, 6, 6, 74⟩,
  ⟨667, 128, 6, 8, 46⟩,
  ⟨667, 129, 6, 8, 72⟩,
  ⟨667, 130, 6, 8, 72⟩,
  ⟨667, 136, 6, 8, 72⟩,
  ⟨667, 137, 6, 8, 88⟩,
  ⟨667, 138, 6, 8, 90⟩,
  ⟨667, 144, 6, 8, 72⟩,
  ⟨667, 145, 6, 8, 88⟩,
  ⟨667, 146, 6, 8, 88⟩,
  ⟨667, 512, 6, 8, 46⟩,
  ⟨667, 513, 6, 8, 72⟩,
  ⟨667, 514, 6, 8, 72⟩,
  ⟨667, 520, 6, 8, 72⟩,
  ⟨667, 521, 6, 8, 88⟩,
  ⟨667, 522, 6, 8, 90⟩,
  ⟨667, 528, 6, 8, 72⟩,
  ⟨667, 529, 6, 8, 88⟩,
  ⟨667, 530, 6, 8, 88⟩,
  ⟨667, 640, 6, 8, 72⟩,
  ⟨667, 641, 4, 10, 86⟩,
  ⟨667, 642, 6, 10, 88⟩,
  ⟨667, 648, 6, 10, 88⟩,
  ⟨667, 649, 4, 10, 90⟩,
  ⟨667, 650, 4, 10, 96⟩,
  ⟨667, 656, 4, 10, 86⟩,
  ⟨667, 657, 4, 10, 86⟩,
  ⟨667, 658, 4, 10, 90⟩,
  ⟨668, 4, 8, 6, 40⟩,
  ⟨668, 8, 8, 8, 40⟩,
  ⟨668, 16, 8, 6, 40⟩,
  ⟨668, 20, 8, 8, 64⟩,
  ⟨668, 128, 8, 8, 40⟩,
  ⟨668, 132, 8, 8, 66⟩,
  ⟨668, 136, 6, 10, 66⟩,
  ⟨668, 144, 8, 8, 66⟩,
  ⟨668, 148, 6, 10, 78⟩,
  ⟨668, 512, 8, 8, 40⟩,
  ⟨668, 516, 8, 8, 66⟩,
  ⟨668, 520, 6, 10, 66⟩,
  ⟨668, 528, 8, 8, 66⟩,
  ⟨668, 532, 6, 10, 78⟩,
  ⟨668, 640, 6, 10, 66⟩,
  ⟨668, 644, 6, 10, 76⟩,
  ⟨668, 648, 6, 10, 76⟩,
  ⟨668, 656, 6, 10, 76⟩,
  ⟨668, 660, 6, 10, 78⟩]

theorem erdos1011PriceS10A6L7EdgeRange666Keys : erdos1011PriceS10A6L7EdgeRange666Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange666Domain 666 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange666Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange666Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange666 {R J : Nat}
    (hR : 666 ≤ R ∧ R < 669) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange666Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange666Keys erdos1011PriceS10A6L7EdgeRange666Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange666
