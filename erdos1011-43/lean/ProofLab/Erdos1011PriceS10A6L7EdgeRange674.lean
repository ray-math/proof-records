import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange674Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange674Table : List Erdos1011PriceWitness := [
  ⟨674, 2, 10, 8, 38⟩,
  ⟨674, 32, 10, 8, 38⟩,
  ⟨674, 34, 8, 8, 56⟩,
  ⟨674, 128, 8, 10, 38⟩,
  ⟨674, 130, 8, 10, 56⟩,
  ⟨674, 160, 8, 10, 56⟩,
  ⟨674, 162, 8, 10, 58⟩,
  ⟨674, 512, 8, 10, 38⟩,
  ⟨674, 514, 8, 10, 56⟩,
  ⟨674, 544, 8, 10, 56⟩,
  ⟨674, 546, 8, 10, 58⟩,
  ⟨674, 640, 6, 10, 56⟩,
  ⟨674, 642, 6, 12, 58⟩,
  ⟨674, 672, 6, 12, 58⟩,
  ⟨674, 674, 0, 12, 48⟩,
  ⟨675, 1, 8, 6, 44⟩,
  ⟨675, 2, 8, 8, 44⟩,
  ⟨675, 32, 8, 6, 42⟩,
  ⟨675, 33, 8, 8, 68⟩,
  ⟨675, 34, 8, 8, 68⟩,
  ⟨675, 128, 8, 8, 44⟩,
  ⟨675, 129, 8, 8, 70⟩,
  ⟨675, 130, 8, 10, 70⟩,
  ⟨675, 160, 8, 8, 68⟩,
  ⟨675, 161, 8, 10, 80⟩,
  ⟨675, 162, 8, 10, 80⟩,
  ⟨675, 512, 8, 8, 44⟩,
  ⟨675, 513, 8, 8, 70⟩,
  ⟨675, 514, 8, 10, 70⟩,
  ⟨675, 544, 8, 8, 68⟩,
  ⟨675, 545, 8, 10, 80⟩,
  ⟨675, 546, 8, 10, 80⟩,
  ⟨675, 640, 6, 10, 64⟩,
  ⟨675, 641, 6, 10, 74⟩,
  ⟨675, 642, 6, 10, 74⟩,
  ⟨675, 672, 6, 10, 74⟩,
  ⟨675, 673, 6, 10, 76⟩,
  ⟨675, 674, 6, 10, 74⟩,
  ⟨676, 4, 10, 8, 38⟩,
  ⟨676, 32, 10, 8, 38⟩,
  ⟨676, 36, 8, 8, 56⟩,
  ⟨676, 128, 8, 10, 38⟩,
  ⟨676, 132, 8, 10, 56⟩,
  ⟨676, 160, 8, 10, 56⟩,
  ⟨676, 164, 8, 10, 58⟩,
  ⟨676, 512, 8, 10, 38⟩,
  ⟨676, 516, 8, 10, 56⟩,
  ⟨676, 544, 8, 10, 56⟩,
  ⟨676, 548, 8, 10, 58⟩,
  ⟨676, 640, 6, 10, 56⟩,
  ⟨676, 644, 6, 12, 58⟩,
  ⟨676, 672, 6, 12, 58⟩,
  ⟨676, 676, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange674Keys : erdos1011PriceS10A6L7EdgeRange674Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange674Domain 674 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange674Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange674Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange674 {R J : Nat}
    (hR : 674 ≤ R ∧ R < 677) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange674Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange674Keys erdos1011PriceS10A6L7EdgeRange674Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange674
