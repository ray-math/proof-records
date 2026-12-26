import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range697Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range697Table : List Erdos1011PriceWitness := [
  ⟨697, 1, 6, 4, 46⟩,
  ⟨697, 8, 6, 6, 46⟩,
  ⟨697, 9, 6, 6, 70⟩,
  ⟨697, 16, 6, 8, 44⟩,
  ⟨697, 17, 6, 8, 70⟩,
  ⟨697, 32, 6, 6, 46⟩,
  ⟨697, 33, 6, 6, 70⟩,
  ⟨697, 40, 6, 6, 72⟩,
  ⟨697, 41, 6, 6, 84⟩,
  ⟨697, 128, 6, 4, 44⟩,
  ⟨697, 129, 6, 4, 70⟩,
  ⟨697, 136, 6, 6, 70⟩,
  ⟨697, 137, 6, 6, 82⟩,
  ⟨697, 144, 6, 6, 70⟩,
  ⟨697, 145, 6, 8, 84⟩,
  ⟨697, 160, 6, 6, 70⟩,
  ⟨697, 161, 6, 6, 84⟩,
  ⟨697, 168, 6, 6, 86⟩,
  ⟨697, 169, 6, 8, 88⟩,
  ⟨697, 512, 6, 8, 44⟩,
  ⟨697, 513, 6, 8, 70⟩,
  ⟨697, 520, 6, 8, 70⟩,
  ⟨697, 521, 4, 8, 84⟩,
  ⟨697, 528, 4, 8, 68⟩,
  ⟨697, 529, 4, 8, 80⟩,
  ⟨697, 544, 6, 8, 70⟩,
  ⟨697, 545, 6, 8, 84⟩,
  ⟨697, 552, 4, 8, 84⟩,
  ⟨697, 553, 4, 8, 86⟩,
  ⟨697, 640, 6, 6, 70⟩,
  ⟨697, 641, 6, 8, 84⟩,
  ⟨697, 648, 6, 8, 84⟩,
  ⟨697, 649, 6, 8, 86⟩,
  ⟨697, 656, 4, 8, 80⟩,
  ⟨697, 657, 4, 8, 86⟩,
  ⟨697, 672, 6, 8, 84⟩,
  ⟨697, 673, 6, 8, 88⟩,
  ⟨697, 680, 4, 8, 90⟩,
  ⟨697, 681, 6, 8, 84⟩,
  ⟨698, 2, 6, 4, 44⟩,
  ⟨698, 8, 6, 6, 44⟩,
  ⟨698, 10, 6, 6, 70⟩,
  ⟨698, 16, 6, 8, 42⟩,
  ⟨698, 18, 6, 8, 68⟩,
  ⟨698, 32, 6, 6, 44⟩,
  ⟨698, 34, 6, 6, 68⟩,
  ⟨698, 40, 6, 6, 68⟩,
  ⟨698, 42, 6, 6, 84⟩,
  ⟨698, 128, 6, 4, 44⟩,
  ⟨698, 130, 6, 4, 68⟩,
  ⟨698, 136, 6, 6, 68⟩,
  ⟨698, 138, 6, 6, 82⟩,
  ⟨698, 144, 6, 8, 68⟩,
  ⟨698, 146, 6, 8, 82⟩,
  ⟨698, 160, 6, 6, 70⟩,
  ⟨698, 162, 6, 6, 82⟩,
  ⟨698, 168, 6, 6, 84⟩,
  ⟨698, 170, 6, 8, 88⟩,
  ⟨698, 512, 6, 8, 42⟩,
  ⟨698, 514, 6, 8, 68⟩,
  ⟨698, 520, 6, 8, 68⟩,
  ⟨698, 522, 6, 8, 84⟩,
  ⟨698, 528, 4, 8, 64⟩,
  ⟨698, 530, 4, 8, 76⟩,
  ⟨698, 544, 6, 8, 68⟩,
  ⟨698, 546, 6, 8, 82⟩,
  ⟨698, 552, 4, 8, 82⟩,
  ⟨698, 554, 4, 8, 88⟩,
  ⟨698, 640, 6, 8, 68⟩,
  ⟨698, 642, 6, 8, 82⟩,
  ⟨698, 648, 6, 8, 82⟩,
  ⟨698, 650, 6, 8, 86⟩,
  ⟨698, 656, 4, 8, 76⟩,
  ⟨698, 658, 4, 8, 80⟩,
  ⟨698, 672, 6, 8, 84⟩,
  ⟨698, 674, 6, 8, 86⟩,
  ⟨698, 680, 4, 8, 88⟩,
  ⟨698, 682, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range697Keys : erdos1011PriceS10A5L9Range697Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range697Domain 697 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range697Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range697Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range697 {R J : Nat}
    (hR : 697 ≤ R ∧ R < 699) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range697Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range697Keys erdos1011PriceS10A5L9Range697Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range697
