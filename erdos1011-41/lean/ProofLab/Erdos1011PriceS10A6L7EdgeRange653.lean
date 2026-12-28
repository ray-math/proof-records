import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange653Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange653Table : List Erdos1011PriceWitness := [
  ⟨653, 1, 8, 6, 42⟩,
  ⟨653, 4, 8, 6, 44⟩,
  ⟨653, 5, 8, 8, 68⟩,
  ⟨653, 8, 8, 8, 44⟩,
  ⟨653, 9, 8, 8, 68⟩,
  ⟨653, 128, 8, 8, 44⟩,
  ⟨653, 129, 8, 8, 68⟩,
  ⟨653, 132, 8, 8, 70⟩,
  ⟨653, 133, 8, 10, 80⟩,
  ⟨653, 136, 8, 10, 70⟩,
  ⟨653, 137, 8, 10, 80⟩,
  ⟨653, 512, 8, 8, 44⟩,
  ⟨653, 513, 8, 8, 68⟩,
  ⟨653, 516, 8, 8, 70⟩,
  ⟨653, 517, 8, 10, 80⟩,
  ⟨653, 520, 8, 10, 70⟩,
  ⟨653, 521, 8, 10, 80⟩,
  ⟨653, 640, 6, 10, 64⟩,
  ⟨653, 641, 6, 10, 74⟩,
  ⟨653, 644, 6, 10, 74⟩,
  ⟨653, 645, 6, 10, 76⟩,
  ⟨653, 648, 6, 10, 74⟩,
  ⟨653, 649, 6, 10, 74⟩,
  ⟨654, 2, 8, 6, 40⟩,
  ⟨654, 4, 8, 8, 40⟩,
  ⟨654, 8, 8, 6, 40⟩,
  ⟨654, 10, 8, 8, 64⟩,
  ⟨654, 128, 8, 8, 40⟩,
  ⟨654, 130, 8, 8, 66⟩,
  ⟨654, 132, 6, 10, 66⟩,
  ⟨654, 136, 8, 8, 66⟩,
  ⟨654, 138, 6, 10, 78⟩,
  ⟨654, 512, 8, 8, 40⟩,
  ⟨654, 514, 8, 8, 66⟩,
  ⟨654, 516, 6, 10, 66⟩,
  ⟨654, 520, 8, 8, 66⟩,
  ⟨654, 522, 6, 10, 78⟩,
  ⟨654, 640, 6, 10, 66⟩,
  ⟨654, 642, 6, 10, 76⟩,
  ⟨654, 644, 6, 10, 76⟩,
  ⟨654, 648, 6, 10, 76⟩,
  ⟨654, 650, 6, 10, 78⟩,
  ⟨655, 1, 6, 6, 44⟩,
  ⟨655, 2, 6, 6, 44⟩,
  ⟨655, 4, 6, 6, 44⟩,
  ⟨655, 5, 6, 8, 70⟩,
  ⟨655, 8, 6, 6, 44⟩,
  ⟨655, 9, 6, 6, 70⟩,
  ⟨655, 10, 6, 8, 70⟩,
  ⟨655, 128, 6, 6, 44⟩,
  ⟨655, 129, 6, 8, 70⟩,
  ⟨655, 130, 6, 8, 70⟩,
  ⟨655, 132, 6, 8, 70⟩,
  ⟨655, 133, 6, 8, 88⟩,
  ⟨655, 136, 6, 8, 70⟩,
  ⟨655, 137, 6, 8, 86⟩,
  ⟨655, 138, 6, 8, 88⟩,
  ⟨655, 512, 6, 6, 44⟩,
  ⟨655, 513, 6, 8, 70⟩,
  ⟨655, 514, 6, 8, 70⟩,
  ⟨655, 516, 6, 8, 70⟩,
  ⟨655, 517, 6, 8, 88⟩,
  ⟨655, 520, 6, 8, 70⟩,
  ⟨655, 521, 6, 8, 86⟩,
  ⟨655, 522, 6, 8, 88⟩,
  ⟨655, 640, 6, 8, 70⟩,
  ⟨655, 641, 6, 8, 88⟩,
  ⟨655, 642, 4, 10, 88⟩,
  ⟨655, 644, 4, 10, 88⟩,
  ⟨655, 645, 4, 10, 94⟩,
  ⟨655, 648, 6, 8, 88⟩,
  ⟨655, 649, 6, 10, 94⟩,
  ⟨655, 650, 4, 10, 94⟩,
  ⟨656, 16, 10, 8, 28⟩,
  ⟨656, 128, 10, 10, 30⟩,
  ⟨656, 144, 10, 10, 40⟩,
  ⟨656, 512, 10, 10, 30⟩,
  ⟨656, 528, 10, 10, 40⟩,
  ⟨656, 640, 8, 12, 40⟩,
  ⟨656, 656, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange653Keys : erdos1011PriceS10A6L7EdgeRange653Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange653Domain 653 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange653Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange653Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange653 {R J : Nat}
    (hR : 653 ≤ R ∧ R < 657) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange653Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange653Keys erdos1011PriceS10A6L7EdgeRange653Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange653
