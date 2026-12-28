import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range748Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range748Table : List Erdos1011PriceWitness := [
  ⟨748, 4, 6, 6, 48⟩,
  ⟨748, 8, 8, 6, 46⟩,
  ⟨748, 32, 8, 6, 46⟩,
  ⟨748, 36, 6, 6, 74⟩,
  ⟨748, 40, 6, 6, 76⟩,
  ⟨748, 64, 6, 6, 48⟩,
  ⟨748, 68, 6, 8, 72⟩,
  ⟨748, 72, 6, 6, 74⟩,
  ⟨748, 128, 6, 8, 46⟩,
  ⟨748, 132, 6, 8, 70⟩,
  ⟨748, 136, 6, 8, 72⟩,
  ⟨748, 160, 6, 8, 72⟩,
  ⟨748, 164, 6, 8, 84⟩,
  ⟨748, 168, 6, 8, 86⟩,
  ⟨748, 192, 6, 8, 70⟩,
  ⟨748, 196, 6, 8, 82⟩,
  ⟨748, 200, 6, 8, 84⟩,
  ⟨748, 512, 6, 8, 46⟩,
  ⟨748, 516, 6, 8, 70⟩,
  ⟨748, 520, 6, 8, 72⟩,
  ⟨748, 544, 6, 8, 72⟩,
  ⟨748, 548, 6, 8, 84⟩,
  ⟨748, 552, 6, 8, 86⟩,
  ⟨748, 576, 6, 8, 70⟩,
  ⟨748, 580, 6, 8, 82⟩,
  ⟨748, 584, 6, 8, 84⟩,
  ⟨748, 640, 6, 8, 68⟩,
  ⟨748, 644, 4, 8, 78⟩,
  ⟨748, 648, 6, 8, 82⟩,
  ⟨748, 672, 6, 8, 82⟩,
  ⟨748, 676, 4, 8, 78⟩,
  ⟨748, 680, 4, 8, 84⟩,
  ⟨748, 704, 4, 8, 78⟩,
  ⟨748, 708, 4, 8, 72⟩,
  ⟨748, 712, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L7Range748Keys : erdos1011PriceS10A4L7Range748Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range748Domain 748 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range748Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range748Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range748 {R J : Nat}
    (hR : 748 ≤ R ∧ R < 749) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range748Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range748Keys erdos1011PriceS10A4L7Range748Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range748
