import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range752Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range752Table : List Erdos1011PriceWitness := [
  ⟨752, 16, 6, 6, 36⟩,
  ⟨752, 32, 6, 6, 36⟩,
  ⟨752, 64, 6, 6, 36⟩,
  ⟨752, 80, 6, 8, 56⟩,
  ⟨752, 128, 6, 6, 36⟩,
  ⟨752, 144, 6, 6, 56⟩,
  ⟨752, 160, 6, 8, 56⟩,
  ⟨752, 512, 6, 6, 36⟩,
  ⟨752, 528, 6, 8, 56⟩,
  ⟨752, 544, 6, 8, 56⟩,
  ⟨752, 576, 6, 8, 56⟩,
  ⟨752, 592, 6, 10, 68⟩,
  ⟨752, 640, 6, 8, 56⟩,
  ⟨752, 656, 6, 8, 66⟩,
  ⟨752, 672, 6, 10, 68⟩,
  ⟨753, 1, 6, 4, 40⟩,
  ⟨753, 16, 6, 6, 42⟩,
  ⟨753, 17, 6, 6, 66⟩,
  ⟨753, 32, 6, 6, 42⟩,
  ⟨753, 33, 6, 6, 66⟩,
  ⟨753, 64, 6, 6, 42⟩,
  ⟨753, 65, 6, 6, 66⟩,
  ⟨753, 80, 6, 8, 68⟩,
  ⟨753, 81, 6, 8, 82⟩,
  ⟨753, 128, 6, 4, 42⟩,
  ⟨753, 129, 6, 6, 66⟩,
  ⟨753, 144, 6, 6, 66⟩,
  ⟨753, 145, 6, 6, 80⟩,
  ⟨753, 160, 6, 6, 68⟩,
  ⟨753, 161, 6, 8, 82⟩,
  ⟨753, 512, 6, 6, 42⟩,
  ⟨753, 513, 6, 6, 66⟩,
  ⟨753, 528, 6, 8, 68⟩,
  ⟨753, 529, 6, 8, 82⟩,
  ⟨753, 544, 4, 8, 68⟩,
  ⟨753, 545, 4, 8, 80⟩,
  ⟨753, 576, 4, 8, 68⟩,
  ⟨753, 577, 4, 8, 80⟩,
  ⟨753, 592, 4, 8, 80⟩,
  ⟨753, 593, 4, 8, 86⟩,
  ⟨753, 640, 6, 6, 68⟩,
  ⟨753, 641, 6, 8, 82⟩,
  ⟨753, 656, 6, 8, 82⟩,
  ⟨753, 657, 6, 8, 86⟩,
  ⟨753, 672, 4, 8, 80⟩,
  ⟨753, 673, 4, 8, 88⟩,
  ⟨754, 2, 6, 4, 36⟩,
  ⟨754, 16, 6, 6, 36⟩,
  ⟨754, 18, 6, 6, 60⟩,
  ⟨754, 32, 6, 6, 36⟩,
  ⟨754, 34, 6, 6, 62⟩,
  ⟨754, 64, 6, 6, 36⟩,
  ⟨754, 66, 6, 6, 62⟩,
  ⟨754, 80, 6, 6, 64⟩,
  ⟨754, 82, 6, 8, 78⟩,
  ⟨754, 128, 6, 6, 36⟩,
  ⟨754, 130, 6, 6, 60⟩,
  ⟨754, 144, 6, 6, 62⟩,
  ⟨754, 146, 6, 6, 74⟩,
  ⟨754, 160, 6, 6, 64⟩,
  ⟨754, 162, 6, 8, 78⟩,
  ⟨754, 512, 6, 6, 36⟩,
  ⟨754, 514, 6, 6, 62⟩,
  ⟨754, 528, 6, 6, 64⟩,
  ⟨754, 530, 6, 8, 78⟩,
  ⟨754, 544, 6, 8, 64⟩,
  ⟨754, 546, 4, 8, 78⟩,
  ⟨754, 576, 6, 8, 64⟩,
  ⟨754, 578, 4, 8, 78⟩,
  ⟨754, 592, 4, 8, 78⟩,
  ⟨754, 594, 4, 8, 84⟩,
  ⟨754, 640, 6, 6, 64⟩,
  ⟨754, 642, 6, 8, 78⟩,
  ⟨754, 656, 4, 8, 80⟩,
  ⟨754, 658, 4, 8, 82⟩,
  ⟨754, 672, 4, 8, 78⟩,
  ⟨754, 674, 4, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range752Keys : erdos1011PriceS10A5L9Range752Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range752Domain 752 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range752Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range752Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range752 {R J : Nat}
    (hR : 752 ≤ R ∧ R < 755) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range752Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range752Keys erdos1011PriceS10A5L9Range752Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range752
