import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range854Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range854Table : List Erdos1011PriceWitness := [
  ⟨854, 2, 8, 6, 48⟩,
  ⟨854, 4, 8, 6, 48⟩,
  ⟨854, 16, 8, 4, 46⟩,
  ⟨854, 18, 8, 6, 78⟩,
  ⟨854, 20, 8, 6, 80⟩,
  ⟨854, 64, 8, 4, 46⟩,
  ⟨854, 66, 8, 6, 80⟩,
  ⟨854, 68, 8, 6, 78⟩,
  ⟨854, 80, 8, 6, 76⟩,
  ⟨854, 82, 6, 6, 96⟩,
  ⟨854, 84, 6, 6, 96⟩,
  ⟨854, 256, 8, 8, 48⟩,
  ⟨854, 258, 6, 8, 74⟩,
  ⟨854, 260, 6, 8, 74⟩,
  ⟨854, 272, 6, 8, 76⟩,
  ⟨854, 274, 6, 8, 88⟩,
  ⟨854, 276, 6, 8, 88⟩,
  ⟨854, 320, 6, 8, 76⟩,
  ⟨854, 322, 6, 8, 88⟩,
  ⟨854, 324, 6, 8, 88⟩,
  ⟨854, 336, 6, 8, 90⟩,
  ⟨854, 338, 6, 8, 90⟩,
  ⟨854, 340, 6, 8, 90⟩,
  ⟨854, 512, 8, 8, 48⟩,
  ⟨854, 514, 6, 8, 74⟩,
  ⟨854, 516, 6, 8, 74⟩,
  ⟨854, 528, 6, 8, 76⟩,
  ⟨854, 530, 6, 8, 88⟩,
  ⟨854, 532, 6, 8, 88⟩,
  ⟨854, 576, 6, 8, 76⟩,
  ⟨854, 578, 6, 8, 88⟩,
  ⟨854, 580, 6, 8, 88⟩,
  ⟨854, 592, 6, 8, 90⟩,
  ⟨854, 594, 6, 8, 90⟩,
  ⟨854, 596, 6, 8, 90⟩,
  ⟨854, 768, 6, 8, 68⟩,
  ⟨854, 770, 4, 8, 74⟩,
  ⟨854, 772, 4, 8, 74⟩,
  ⟨854, 784, 4, 8, 82⟩,
  ⟨854, 786, 4, 8, 76⟩,
  ⟨854, 788, 4, 8, 76⟩,
  ⟨854, 832, 4, 8, 82⟩,
  ⟨854, 834, 4, 8, 76⟩,
  ⟨854, 836, 4, 8, 76⟩,
  ⟨854, 848, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range854Keys : erdos1011PriceS10A4L7Range854Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range854Domain 854 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range854Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range854Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range854 {R J : Nat}
    (hR : 854 ≤ R ∧ R < 855) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range854Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range854Keys erdos1011PriceS10A4L7Range854Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range854
