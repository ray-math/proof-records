import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range998J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 928))
def erdos1011PriceS10A4L5Range998J0Table : List Erdos1011PriceWitness := [
  ⟨998, 2, 4, 4, 38⟩,
  ⟨998, 4, 4, 4, 38⟩,
  ⟨998, 32, 4, 4, 38⟩,
  ⟨998, 34, 4, 6, 60⟩,
  ⟨998, 36, 4, 6, 60⟩,
  ⟨998, 64, 4, 4, 38⟩,
  ⟨998, 66, 4, 6, 60⟩,
  ⟨998, 68, 4, 6, 60⟩,
  ⟨998, 96, 4, 6, 60⟩,
  ⟨998, 98, 4, 6, 78⟩,
  ⟨998, 100, 4, 6, 78⟩,
  ⟨998, 128, 4, 4, 38⟩,
  ⟨998, 130, 4, 6, 60⟩,
  ⟨998, 132, 4, 6, 60⟩,
  ⟨998, 160, 4, 6, 60⟩,
  ⟨998, 162, 4, 6, 78⟩,
  ⟨998, 164, 4, 6, 78⟩,
  ⟨998, 192, 4, 6, 60⟩,
  ⟨998, 194, 4, 6, 78⟩,
  ⟨998, 196, 4, 6, 78⟩,
  ⟨998, 224, 4, 8, 76⟩,
  ⟨998, 226, 3, 8, 84⟩,
  ⟨998, 228, 3, 8, 84⟩,
  ⟨998, 256, 4, 4, 38⟩,
  ⟨998, 258, 4, 6, 60⟩,
  ⟨998, 260, 4, 6, 60⟩,
  ⟨998, 288, 4, 6, 60⟩,
  ⟨998, 290, 4, 6, 78⟩,
  ⟨998, 292, 4, 6, 78⟩,
  ⟨998, 320, 4, 6, 60⟩,
  ⟨998, 322, 4, 6, 78⟩,
  ⟨998, 324, 4, 6, 78⟩,
  ⟨998, 352, 4, 8, 76⟩,
  ⟨998, 354, 3, 8, 84⟩,
  ⟨998, 356, 3, 8, 84⟩,
  ⟨998, 384, 4, 6, 60⟩,
  ⟨998, 386, 4, 6, 78⟩,
  ⟨998, 388, 4, 6, 78⟩,
  ⟨998, 416, 4, 8, 76⟩,
  ⟨998, 418, 3, 8, 84⟩,
  ⟨998, 420, 3, 8, 84⟩,
  ⟨998, 448, 4, 8, 76⟩,
  ⟨998, 450, 3, 8, 84⟩,
  ⟨998, 452, 3, 8, 84⟩,
  ⟨998, 480, 3, 8, 78⟩,
  ⟨998, 512, 4, 4, 38⟩,
  ⟨998, 514, 4, 6, 60⟩,
  ⟨998, 516, 4, 6, 60⟩,
  ⟨998, 544, 4, 6, 60⟩,
  ⟨998, 546, 4, 6, 78⟩,
  ⟨998, 548, 4, 6, 78⟩,
  ⟨998, 576, 4, 6, 60⟩,
  ⟨998, 578, 4, 6, 78⟩,
  ⟨998, 580, 4, 6, 78⟩,
  ⟨998, 608, 4, 8, 76⟩,
  ⟨998, 610, 3, 8, 84⟩,
  ⟨998, 612, 3, 8, 84⟩,
  ⟨998, 640, 4, 6, 60⟩,
  ⟨998, 642, 4, 6, 78⟩,
  ⟨998, 644, 4, 6, 78⟩,
  ⟨998, 672, 4, 8, 76⟩,
  ⟨998, 674, 3, 8, 84⟩,
  ⟨998, 676, 3, 8, 84⟩,
  ⟨998, 704, 4, 8, 76⟩,
  ⟨998, 706, 3, 8, 84⟩,
  ⟨998, 708, 3, 8, 84⟩,
  ⟨998, 736, 3, 8, 78⟩,
  ⟨998, 768, 4, 6, 60⟩,
  ⟨998, 770, 4, 6, 78⟩,
  ⟨998, 772, 4, 6, 78⟩,
  ⟨998, 800, 4, 8, 76⟩,
  ⟨998, 802, 3, 8, 84⟩,
  ⟨998, 804, 3, 8, 84⟩,
  ⟨998, 832, 4, 8, 76⟩,
  ⟨998, 834, 3, 8, 84⟩,
  ⟨998, 836, 3, 8, 84⟩,
  ⟨998, 864, 3, 8, 78⟩,
  ⟨998, 896, 4, 8, 76⟩,
  ⟨998, 898, 3, 8, 84⟩,
  ⟨998, 900, 3, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range998J0Keys : erdos1011PriceS10A4L5Range998J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range998J0Domain 998 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range998J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range998J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range998J0 {R J : Nat}
    (hR : 998 ≤ R ∧ R < 999) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 928)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range998J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range998J0Keys erdos1011PriceS10A4L5Range998J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range998J0
