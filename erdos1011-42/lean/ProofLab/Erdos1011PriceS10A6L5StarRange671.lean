import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange671Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange671Table : List Erdos1011PriceWitness := [
  ⟨671, 1, 6, 6, 56⟩,
  ⟨671, 2, 6, 6, 56⟩,
  ⟨671, 4, 6, 6, 56⟩,
  ⟨671, 5, 6, 8, 88⟩,
  ⟨671, 8, 6, 6, 56⟩,
  ⟨671, 9, 6, 8, 88⟩,
  ⟨671, 10, 6, 8, 88⟩,
  ⟨671, 16, 6, 6, 56⟩,
  ⟨671, 18, 6, 8, 88⟩,
  ⟨671, 20, 6, 8, 88⟩,
  ⟨671, 128, 6, 6, 56⟩,
  ⟨671, 129, 6, 8, 88⟩,
  ⟨671, 130, 6, 8, 88⟩,
  ⟨671, 132, 6, 8, 88⟩,
  ⟨671, 133, 6, 10, 112⟩,
  ⟨671, 136, 6, 8, 88⟩,
  ⟨671, 137, 6, 10, 112⟩,
  ⟨671, 138, 6, 10, 112⟩,
  ⟨671, 144, 6, 8, 88⟩,
  ⟨671, 146, 6, 10, 112⟩,
  ⟨671, 148, 6, 10, 112⟩,
  ⟨671, 512, 6, 6, 56⟩,
  ⟨671, 513, 6, 8, 88⟩,
  ⟨671, 514, 6, 8, 88⟩,
  ⟨671, 516, 6, 8, 88⟩,
  ⟨671, 517, 6, 10, 112⟩,
  ⟨671, 520, 6, 8, 88⟩,
  ⟨671, 521, 6, 10, 112⟩,
  ⟨671, 522, 6, 10, 112⟩,
  ⟨671, 528, 6, 8, 88⟩,
  ⟨671, 530, 6, 10, 112⟩,
  ⟨671, 532, 6, 10, 112⟩,
  ⟨671, 640, 6, 8, 88⟩,
  ⟨671, 641, 6, 10, 112⟩,
  ⟨671, 642, 6, 10, 112⟩,
  ⟨671, 644, 6, 10, 112⟩,
  ⟨671, 645, 5, 12, 126⟩,
  ⟨671, 648, 6, 10, 112⟩,
  ⟨671, 649, 5, 12, 126⟩,
  ⟨671, 650, 5, 12, 126⟩,
  ⟨671, 656, 6, 10, 112⟩,
  ⟨671, 658, 5, 12, 126⟩,
  ⟨671, 660, 5, 12, 126⟩,
  ⟨672, 32, 10, 10, 30⟩,
  ⟨672, 128, 10, 10, 30⟩,
  ⟨672, 160, 10, 12, 44⟩,
  ⟨672, 512, 10, 10, 30⟩,
  ⟨672, 544, 10, 12, 44⟩,
  ⟨672, 640, 10, 12, 44⟩,
  ⟨672, 672, 0, 12, 36⟩,
  ⟨673, 1, 10, 8, 38⟩,
  ⟨673, 32, 10, 10, 40⟩,
  ⟨673, 33, 10, 10, 60⟩,
  ⟨673, 128, 10, 10, 40⟩,
  ⟨673, 129, 10, 10, 60⟩,
  ⟨673, 160, 8, 12, 62⟩,
  ⟨673, 161, 8, 12, 66⟩,
  ⟨673, 512, 10, 10, 40⟩,
  ⟨673, 513, 10, 10, 60⟩,
  ⟨673, 544, 8, 12, 62⟩,
  ⟨673, 545, 8, 12, 66⟩,
  ⟨673, 640, 8, 12, 62⟩,
  ⟨673, 641, 8, 12, 66⟩,
  ⟨673, 672, 6, 12, 58⟩,
  ⟨673, 673, 0, 12, 48⟩,
  ⟨674, 2, 10, 8, 38⟩,
  ⟨674, 32, 10, 10, 40⟩,
  ⟨674, 34, 10, 10, 60⟩,
  ⟨674, 128, 10, 10, 40⟩,
  ⟨674, 130, 10, 10, 60⟩,
  ⟨674, 160, 8, 12, 62⟩,
  ⟨674, 162, 8, 12, 66⟩,
  ⟨674, 512, 10, 10, 40⟩,
  ⟨674, 514, 10, 10, 60⟩,
  ⟨674, 544, 8, 12, 62⟩,
  ⟨674, 546, 8, 12, 66⟩,
  ⟨674, 640, 8, 12, 62⟩,
  ⟨674, 642, 8, 12, 66⟩,
  ⟨674, 672, 6, 12, 58⟩,
  ⟨674, 674, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange671Keys : erdos1011PriceS10A6L5StarRange671Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange671Domain 671 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange671Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange671Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange671 {R J : Nat}
    (hR : 671 ≤ R ∧ R < 675) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange671Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange671Keys erdos1011PriceS10A6L5StarRange671Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange671
