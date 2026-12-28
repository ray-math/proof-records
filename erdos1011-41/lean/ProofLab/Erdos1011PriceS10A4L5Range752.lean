import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range752Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range752Table : List Erdos1011PriceWitness := [
  ⟨752, 16, 8, 6, 38⟩,
  ⟨752, 32, 8, 8, 40⟩,
  ⟨752, 48, 8, 8, 64⟩,
  ⟨752, 64, 8, 8, 40⟩,
  ⟨752, 80, 8, 8, 64⟩,
  ⟨752, 96, 6, 8, 64⟩,
  ⟨752, 112, 6, 8, 72⟩,
  ⟨752, 128, 8, 8, 40⟩,
  ⟨752, 144, 8, 8, 64⟩,
  ⟨752, 160, 6, 8, 64⟩,
  ⟨752, 176, 6, 8, 72⟩,
  ⟨752, 192, 6, 8, 64⟩,
  ⟨752, 208, 6, 8, 72⟩,
  ⟨752, 224, 6, 8, 66⟩,
  ⟨752, 240, 6, 8, 62⟩,
  ⟨752, 512, 8, 8, 40⟩,
  ⟨752, 528, 8, 8, 64⟩,
  ⟨752, 544, 6, 8, 64⟩,
  ⟨752, 560, 6, 8, 72⟩,
  ⟨752, 576, 6, 8, 64⟩,
  ⟨752, 592, 6, 8, 72⟩,
  ⟨752, 608, 6, 8, 66⟩,
  ⟨752, 624, 6, 8, 62⟩,
  ⟨752, 640, 6, 8, 64⟩,
  ⟨752, 656, 6, 8, 72⟩,
  ⟨752, 672, 6, 8, 66⟩,
  ⟨752, 688, 6, 8, 62⟩,
  ⟨752, 704, 6, 8, 66⟩,
  ⟨752, 720, 6, 8, 62⟩,
  ⟨752, 736, 4, 8, 52⟩,
  ⟨753, 1, 6, 6, 44⟩,
  ⟨753, 16, 6, 6, 44⟩,
  ⟨753, 32, 6, 6, 44⟩,
  ⟨753, 33, 6, 8, 70⟩,
  ⟨753, 48, 6, 8, 70⟩,
  ⟨753, 64, 6, 6, 44⟩,
  ⟨753, 65, 6, 8, 70⟩,
  ⟨753, 80, 6, 8, 70⟩,
  ⟨753, 96, 6, 8, 68⟩,
  ⟨753, 97, 6, 8, 82⟩,
  ⟨753, 112, 6, 8, 82⟩,
  ⟨753, 128, 6, 6, 44⟩,
  ⟨753, 129, 6, 8, 70⟩,
  ⟨753, 144, 6, 8, 70⟩,
  ⟨753, 160, 6, 8, 68⟩,
  ⟨753, 161, 6, 8, 82⟩,
  ⟨753, 176, 6, 8, 82⟩,
  ⟨753, 192, 6, 8, 68⟩,
  ⟨753, 193, 6, 8, 82⟩,
  ⟨753, 208, 6, 8, 82⟩,
  ⟨753, 224, 4, 8, 80⟩,
  ⟨753, 225, 4, 8, 80⟩,
  ⟨753, 240, 4, 8, 80⟩,
  ⟨753, 512, 6, 6, 44⟩,
  ⟨753, 513, 6, 8, 70⟩,
  ⟨753, 528, 6, 8, 70⟩,
  ⟨753, 544, 6, 8, 68⟩,
  ⟨753, 545, 6, 8, 82⟩,
  ⟨753, 560, 6, 8, 82⟩,
  ⟨753, 576, 6, 8, 68⟩,
  ⟨753, 577, 6, 8, 82⟩,
  ⟨753, 592, 6, 8, 82⟩,
  ⟨753, 608, 4, 8, 80⟩,
  ⟨753, 609, 4, 8, 80⟩,
  ⟨753, 624, 4, 8, 80⟩,
  ⟨753, 640, 6, 8, 68⟩,
  ⟨753, 641, 6, 8, 82⟩,
  ⟨753, 656, 6, 8, 82⟩,
  ⟨753, 672, 4, 8, 80⟩,
  ⟨753, 673, 4, 8, 80⟩,
  ⟨753, 688, 4, 8, 80⟩,
  ⟨753, 704, 4, 8, 80⟩,
  ⟨753, 705, 4, 8, 80⟩,
  ⟨753, 720, 4, 8, 80⟩,
  ⟨753, 736, 4, 8, 72⟩]

theorem erdos1011PriceS10A4L5Range752Keys : erdos1011PriceS10A4L5Range752Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range752Domain 752 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range752Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range752Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range752 {R J : Nat}
    (hR : 752 ≤ R ∧ R < 754) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range752Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range752Keys erdos1011PriceS10A4L5Range752Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range752
