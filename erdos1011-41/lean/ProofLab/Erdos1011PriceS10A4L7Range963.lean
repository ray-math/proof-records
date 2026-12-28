import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range963Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range963Table : List Erdos1011PriceWitness := [
  ⟨963, 1, 6, 6, 36⟩,
  ⟨963, 2, 6, 4, 36⟩,
  ⟨963, 64, 6, 4, 36⟩,
  ⟨963, 66, 6, 6, 60⟩,
  ⟨963, 128, 6, 6, 36⟩,
  ⟨963, 129, 4, 8, 64⟩,
  ⟨963, 130, 6, 6, 62⟩,
  ⟨963, 192, 6, 6, 62⟩,
  ⟨963, 194, 4, 8, 78⟩,
  ⟨963, 256, 6, 6, 36⟩,
  ⟨963, 257, 4, 8, 64⟩,
  ⟨963, 258, 6, 6, 62⟩,
  ⟨963, 320, 6, 6, 62⟩,
  ⟨963, 322, 4, 8, 78⟩,
  ⟨963, 384, 4, 8, 64⟩,
  ⟨963, 385, 4, 8, 70⟩,
  ⟨963, 386, 4, 8, 74⟩,
  ⟨963, 448, 4, 8, 74⟩,
  ⟨963, 450, 4, 8, 76⟩,
  ⟨963, 512, 6, 6, 36⟩,
  ⟨963, 513, 4, 8, 64⟩,
  ⟨963, 514, 6, 6, 62⟩,
  ⟨963, 576, 6, 6, 62⟩,
  ⟨963, 578, 4, 8, 78⟩,
  ⟨963, 640, 4, 8, 64⟩,
  ⟨963, 641, 4, 8, 70⟩,
  ⟨963, 642, 4, 8, 74⟩,
  ⟨963, 704, 4, 8, 74⟩,
  ⟨963, 706, 4, 8, 76⟩,
  ⟨963, 768, 4, 8, 64⟩,
  ⟨963, 769, 4, 8, 70⟩,
  ⟨963, 770, 4, 8, 74⟩,
  ⟨963, 832, 4, 8, 74⟩,
  ⟨963, 834, 4, 8, 76⟩,
  ⟨963, 896, 4, 8, 70⟩,
  ⟨963, 897, 3, 8, 68⟩,
  ⟨963, 898, 4, 8, 72⟩,
  ⟨963, 960, 4, 8, 72⟩,
  ⟨964, 4, 8, 6, 38⟩,
  ⟨964, 64, 8, 6, 38⟩,
  ⟨964, 68, 6, 6, 60⟩,
  ⟨964, 128, 6, 8, 40⟩,
  ⟨964, 132, 6, 8, 60⟩,
  ⟨964, 192, 6, 8, 60⟩,
  ⟨964, 196, 6, 8, 68⟩,
  ⟨964, 256, 6, 8, 40⟩,
  ⟨964, 260, 6, 8, 60⟩,
  ⟨964, 320, 6, 8, 60⟩,
  ⟨964, 324, 6, 8, 68⟩,
  ⟨964, 384, 6, 8, 56⟩,
  ⟨964, 388, 6, 8, 64⟩,
  ⟨964, 448, 6, 8, 64⟩,
  ⟨964, 452, 6, 8, 60⟩,
  ⟨964, 512, 6, 8, 40⟩,
  ⟨964, 516, 6, 8, 60⟩,
  ⟨964, 576, 6, 8, 60⟩,
  ⟨964, 580, 6, 8, 68⟩,
  ⟨964, 640, 6, 8, 56⟩,
  ⟨964, 644, 6, 8, 64⟩,
  ⟨964, 704, 6, 8, 64⟩,
  ⟨964, 708, 6, 8, 60⟩,
  ⟨964, 768, 6, 8, 56⟩,
  ⟨964, 772, 6, 8, 64⟩,
  ⟨964, 832, 6, 8, 64⟩,
  ⟨964, 836, 6, 8, 60⟩,
  ⟨964, 896, 4, 8, 56⟩,
  ⟨964, 900, 4, 8, 52⟩,
  ⟨964, 960, 4, 8, 52⟩]

theorem erdos1011PriceS10A4L7Range963Keys : erdos1011PriceS10A4L7Range963Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range963Domain 963 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range963Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range963Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range963 {R J : Nat}
    (hR : 963 ≤ R ∧ R < 965) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range963Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range963Keys erdos1011PriceS10A4L7Range963Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range963
