import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range976Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range976Table : List Erdos1011PriceWitness := [
  ⟨976, 16, 8, 4, 38⟩,
  ⟨976, 64, 8, 6, 38⟩,
  ⟨976, 80, 8, 6, 62⟩,
  ⟨976, 128, 6, 8, 40⟩,
  ⟨976, 144, 6, 8, 60⟩,
  ⟨976, 256, 8, 6, 40⟩,
  ⟨976, 272, 6, 6, 62⟩,
  ⟨976, 320, 6, 6, 64⟩,
  ⟨976, 336, 6, 8, 72⟩,
  ⟨976, 512, 6, 8, 40⟩,
  ⟨976, 528, 6, 8, 60⟩,
  ⟨976, 576, 6, 8, 60⟩,
  ⟨976, 592, 6, 8, 68⟩,
  ⟨976, 640, 6, 8, 54⟩,
  ⟨976, 656, 6, 8, 62⟩,
  ⟨976, 768, 6, 8, 58⟩,
  ⟨976, 784, 6, 8, 66⟩,
  ⟨976, 832, 6, 8, 66⟩,
  ⟨976, 848, 6, 8, 62⟩,
  ⟨977, 1, 6, 6, 42⟩,
  ⟨977, 16, 6, 4, 40⟩,
  ⟨977, 17, 6, 6, 66⟩,
  ⟨977, 64, 6, 4, 42⟩,
  ⟨977, 65, 6, 6, 66⟩,
  ⟨977, 80, 6, 6, 66⟩,
  ⟨977, 81, 6, 6, 80⟩,
  ⟨977, 128, 6, 6, 42⟩,
  ⟨977, 129, 6, 8, 68⟩,
  ⟨977, 144, 6, 6, 66⟩,
  ⟨977, 145, 6, 8, 82⟩,
  ⟨977, 256, 6, 6, 42⟩,
  ⟨977, 272, 6, 6, 66⟩,
  ⟨977, 320, 6, 6, 68⟩,
  ⟨977, 336, 6, 8, 82⟩,
  ⟨977, 512, 6, 6, 42⟩,
  ⟨977, 513, 6, 8, 68⟩,
  ⟨977, 528, 6, 6, 66⟩,
  ⟨977, 529, 6, 8, 82⟩,
  ⟨977, 576, 6, 6, 68⟩,
  ⟨977, 577, 6, 8, 82⟩,
  ⟨977, 592, 6, 8, 82⟩,
  ⟨977, 593, 6, 8, 84⟩,
  ⟨977, 640, 4, 8, 66⟩,
  ⟨977, 641, 4, 8, 74⟩,
  ⟨977, 656, 4, 8, 78⟩,
  ⟨977, 657, 4, 8, 78⟩,
  ⟨977, 768, 4, 8, 66⟩,
  ⟨977, 784, 4, 8, 78⟩,
  ⟨977, 832, 4, 8, 76⟩,
  ⟨977, 848, 4, 8, 80⟩]

theorem erdos1011PriceS10A4L9Range976Keys : erdos1011PriceS10A4L9Range976Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range976Domain 976 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range976Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range976Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range976 {R J : Nat}
    (hR : 976 ≤ R ∧ R < 978) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range976Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range976Keys erdos1011PriceS10A4L9Range976Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range976
