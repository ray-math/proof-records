import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range732Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range732Table : List Erdos1011PriceWitness := [
  ⟨732, 4, 6, 6, 40⟩,
  ⟨732, 8, 6, 6, 40⟩,
  ⟨732, 16, 6, 4, 40⟩,
  ⟨732, 20, 6, 6, 64⟩,
  ⟨732, 64, 6, 4, 40⟩,
  ⟨732, 68, 6, 6, 64⟩,
  ⟨732, 72, 6, 6, 66⟩,
  ⟨732, 80, 6, 6, 66⟩,
  ⟨732, 84, 6, 6, 82⟩,
  ⟨732, 128, 6, 6, 40⟩,
  ⟨732, 132, 6, 6, 66⟩,
  ⟨732, 136, 6, 8, 66⟩,
  ⟨732, 144, 6, 6, 64⟩,
  ⟨732, 148, 6, 6, 80⟩,
  ⟨732, 512, 6, 6, 40⟩,
  ⟨732, 516, 6, 8, 66⟩,
  ⟨732, 520, 4, 8, 60⟩,
  ⟨732, 528, 6, 6, 66⟩,
  ⟨732, 532, 4, 8, 78⟩,
  ⟨732, 576, 6, 6, 66⟩,
  ⟨732, 580, 4, 8, 78⟩,
  ⟨732, 584, 4, 8, 70⟩,
  ⟨732, 592, 4, 8, 80⟩,
  ⟨732, 596, 4, 8, 80⟩,
  ⟨732, 640, 6, 8, 66⟩,
  ⟨732, 644, 4, 8, 76⟩,
  ⟨732, 648, 4, 8, 68⟩,
  ⟨732, 656, 4, 8, 78⟩,
  ⟨732, 660, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L9Range732Keys : erdos1011PriceS10A4L9Range732Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range732Domain 732 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range732Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range732Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range732 {R J : Nat}
    (hR : 732 ≤ R ∧ R < 733) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range732Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range732Keys erdos1011PriceS10A4L9Range732Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range732
