import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range760Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range760Table : List Erdos1011PriceWitness := [
  ⟨760, 8, 6, 6, 44⟩,
  ⟨760, 16, 6, 6, 44⟩,
  ⟨760, 32, 6, 6, 44⟩,
  ⟨760, 40, 6, 8, 70⟩,
  ⟨760, 48, 6, 8, 70⟩,
  ⟨760, 64, 6, 6, 44⟩,
  ⟨760, 72, 6, 8, 70⟩,
  ⟨760, 80, 6, 8, 70⟩,
  ⟨760, 96, 6, 8, 68⟩,
  ⟨760, 104, 6, 8, 82⟩,
  ⟨760, 112, 6, 8, 82⟩,
  ⟨760, 128, 6, 6, 44⟩,
  ⟨760, 136, 6, 8, 70⟩,
  ⟨760, 144, 6, 8, 70⟩,
  ⟨760, 160, 6, 8, 68⟩,
  ⟨760, 168, 6, 8, 82⟩,
  ⟨760, 176, 6, 8, 82⟩,
  ⟨760, 192, 6, 8, 68⟩,
  ⟨760, 200, 6, 8, 82⟩,
  ⟨760, 208, 6, 8, 82⟩,
  ⟨760, 224, 4, 8, 80⟩,
  ⟨760, 232, 4, 8, 80⟩,
  ⟨760, 240, 4, 8, 80⟩,
  ⟨760, 512, 6, 6, 44⟩,
  ⟨760, 520, 6, 8, 70⟩,
  ⟨760, 528, 6, 8, 70⟩,
  ⟨760, 544, 6, 8, 68⟩,
  ⟨760, 552, 6, 8, 82⟩,
  ⟨760, 560, 6, 8, 82⟩,
  ⟨760, 576, 6, 8, 68⟩,
  ⟨760, 584, 6, 8, 82⟩,
  ⟨760, 592, 6, 8, 82⟩,
  ⟨760, 608, 4, 8, 80⟩,
  ⟨760, 616, 4, 8, 80⟩,
  ⟨760, 624, 4, 8, 80⟩,
  ⟨760, 640, 6, 8, 68⟩,
  ⟨760, 648, 6, 8, 82⟩,
  ⟨760, 656, 6, 8, 82⟩,
  ⟨760, 672, 4, 8, 80⟩,
  ⟨760, 680, 4, 8, 80⟩,
  ⟨760, 688, 4, 8, 80⟩,
  ⟨760, 704, 4, 8, 80⟩,
  ⟨760, 712, 4, 8, 80⟩,
  ⟨760, 720, 4, 8, 80⟩,
  ⟨760, 736, 4, 8, 72⟩]

theorem erdos1011PriceS10A4L5Range760Keys : erdos1011PriceS10A4L5Range760Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range760Domain 760 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range760Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range760Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range760 {R J : Nat}
    (hR : 760 ≤ R ∧ R < 761) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range760Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range760Keys erdos1011PriceS10A4L5Range760Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range760
