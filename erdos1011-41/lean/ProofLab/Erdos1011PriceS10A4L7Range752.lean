import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range752Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range752Table : List Erdos1011PriceWitness := [
  ⟨752, 16, 8, 6, 40⟩,
  ⟨752, 32, 8, 8, 40⟩,
  ⟨752, 64, 8, 6, 40⟩,
  ⟨752, 80, 8, 8, 64⟩,
  ⟨752, 128, 8, 8, 40⟩,
  ⟨752, 144, 8, 8, 64⟩,
  ⟨752, 160, 6, 8, 62⟩,
  ⟨752, 192, 8, 8, 64⟩,
  ⟨752, 208, 6, 8, 72⟩,
  ⟨752, 512, 8, 8, 40⟩,
  ⟨752, 528, 8, 8, 64⟩,
  ⟨752, 544, 6, 8, 62⟩,
  ⟨752, 576, 8, 8, 64⟩,
  ⟨752, 592, 6, 8, 72⟩,
  ⟨752, 640, 6, 8, 62⟩,
  ⟨752, 656, 6, 8, 68⟩,
  ⟨752, 672, 6, 8, 64⟩,
  ⟨752, 704, 6, 8, 68⟩,
  ⟨752, 720, 6, 8, 62⟩,
  ⟨753, 1, 6, 6, 44⟩,
  ⟨753, 16, 6, 6, 44⟩,
  ⟨753, 17, 6, 6, 70⟩,
  ⟨753, 32, 6, 6, 44⟩,
  ⟨753, 33, 6, 8, 70⟩,
  ⟨753, 64, 6, 6, 44⟩,
  ⟨753, 80, 6, 8, 70⟩,
  ⟨753, 128, 6, 6, 44⟩,
  ⟨753, 129, 6, 8, 70⟩,
  ⟨753, 144, 6, 8, 70⟩,
  ⟨753, 145, 6, 8, 84⟩,
  ⟨753, 160, 6, 8, 68⟩,
  ⟨753, 161, 6, 8, 82⟩,
  ⟨753, 192, 6, 8, 68⟩,
  ⟨753, 208, 6, 8, 82⟩,
  ⟨753, 512, 6, 6, 44⟩,
  ⟨753, 513, 6, 8, 70⟩,
  ⟨753, 528, 6, 8, 70⟩,
  ⟨753, 529, 6, 8, 84⟩,
  ⟨753, 544, 6, 8, 68⟩,
  ⟨753, 545, 6, 8, 82⟩,
  ⟨753, 576, 6, 8, 68⟩,
  ⟨753, 592, 6, 8, 82⟩,
  ⟨753, 640, 6, 8, 68⟩,
  ⟨753, 641, 6, 8, 82⟩,
  ⟨753, 656, 6, 8, 82⟩,
  ⟨753, 657, 6, 8, 84⟩,
  ⟨753, 672, 4, 8, 80⟩,
  ⟨753, 673, 4, 8, 80⟩,
  ⟨753, 704, 4, 8, 80⟩,
  ⟨753, 720, 4, 8, 80⟩]

theorem erdos1011PriceS10A4L7Range752Keys : erdos1011PriceS10A4L7Range752Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range752Domain 752 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range752Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range752Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range752 {R J : Nat}
    (hR : 752 ≤ R ∧ R < 754) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range752Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range752Keys erdos1011PriceS10A4L7Range752Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range752
