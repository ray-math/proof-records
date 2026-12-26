import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range976Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range976Table : List Erdos1011PriceWitness := [
  ⟨976, 16, 8, 4, 38⟩,
  ⟨976, 64, 8, 4, 38⟩,
  ⟨976, 80, 8, 6, 60⟩,
  ⟨976, 128, 8, 8, 40⟩,
  ⟨976, 144, 6, 8, 64⟩,
  ⟨976, 192, 6, 8, 64⟩,
  ⟨976, 208, 6, 8, 72⟩,
  ⟨976, 256, 8, 8, 40⟩,
  ⟨976, 272, 6, 8, 64⟩,
  ⟨976, 320, 6, 8, 64⟩,
  ⟨976, 336, 6, 8, 72⟩,
  ⟨976, 384, 6, 8, 58⟩,
  ⟨976, 400, 6, 8, 66⟩,
  ⟨976, 448, 6, 8, 66⟩,
  ⟨976, 464, 6, 8, 62⟩,
  ⟨976, 512, 8, 8, 40⟩,
  ⟨976, 528, 6, 8, 64⟩,
  ⟨976, 576, 6, 8, 64⟩,
  ⟨976, 592, 6, 8, 72⟩,
  ⟨976, 640, 6, 8, 58⟩,
  ⟨976, 656, 6, 8, 66⟩,
  ⟨976, 704, 6, 8, 66⟩,
  ⟨976, 720, 6, 8, 62⟩,
  ⟨976, 768, 6, 8, 58⟩,
  ⟨976, 784, 6, 8, 66⟩,
  ⟨976, 832, 6, 8, 66⟩,
  ⟨976, 848, 6, 8, 62⟩,
  ⟨976, 896, 4, 8, 52⟩,
  ⟨976, 912, 2, 8, 50⟩,
  ⟨976, 960, 2, 8, 50⟩,
  ⟨977, 1, 6, 6, 42⟩,
  ⟨977, 16, 6, 4, 40⟩,
  ⟨977, 17, 6, 6, 66⟩,
  ⟨977, 64, 6, 4, 42⟩,
  ⟨977, 80, 6, 6, 66⟩,
  ⟨977, 128, 6, 6, 42⟩,
  ⟨977, 129, 6, 8, 68⟩,
  ⟨977, 144, 6, 6, 66⟩,
  ⟨977, 145, 6, 8, 82⟩,
  ⟨977, 192, 6, 6, 68⟩,
  ⟨977, 208, 6, 8, 82⟩,
  ⟨977, 256, 6, 6, 42⟩,
  ⟨977, 257, 6, 8, 68⟩,
  ⟨977, 272, 6, 6, 66⟩,
  ⟨977, 273, 6, 8, 82⟩,
  ⟨977, 320, 6, 6, 68⟩,
  ⟨977, 336, 6, 8, 82⟩,
  ⟨977, 384, 4, 8, 66⟩,
  ⟨977, 385, 4, 8, 74⟩,
  ⟨977, 400, 4, 8, 78⟩,
  ⟨977, 401, 4, 8, 78⟩,
  ⟨977, 448, 4, 8, 76⟩,
  ⟨977, 464, 4, 8, 80⟩,
  ⟨977, 512, 6, 6, 42⟩,
  ⟨977, 513, 6, 8, 68⟩,
  ⟨977, 528, 6, 6, 66⟩,
  ⟨977, 529, 6, 8, 82⟩,
  ⟨977, 576, 6, 6, 68⟩,
  ⟨977, 592, 6, 8, 82⟩,
  ⟨977, 640, 4, 8, 66⟩,
  ⟨977, 641, 4, 8, 74⟩,
  ⟨977, 656, 4, 8, 78⟩,
  ⟨977, 657, 4, 8, 78⟩,
  ⟨977, 704, 4, 8, 76⟩,
  ⟨977, 720, 4, 8, 80⟩,
  ⟨977, 768, 4, 8, 66⟩,
  ⟨977, 769, 4, 8, 74⟩,
  ⟨977, 784, 4, 8, 78⟩,
  ⟨977, 785, 4, 8, 78⟩,
  ⟨977, 832, 4, 8, 76⟩,
  ⟨977, 848, 4, 8, 80⟩,
  ⟨977, 896, 4, 8, 66⟩,
  ⟨977, 897, 3, 8, 64⟩,
  ⟨977, 912, 4, 8, 70⟩,
  ⟨977, 960, 3, 8, 67⟩]

theorem erdos1011PriceS10A4L7Range976Keys : erdos1011PriceS10A4L7Range976Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range976Domain 976 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range976Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range976Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range976 {R J : Nat}
    (hR : 976 ≤ R ∧ R < 978) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range976Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range976Keys erdos1011PriceS10A4L7Range976Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range976
