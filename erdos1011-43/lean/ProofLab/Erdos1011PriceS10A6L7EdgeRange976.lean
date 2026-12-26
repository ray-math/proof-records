import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange976Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange976Table : List Erdos1011PriceWitness := [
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
  ⟨976, 384, 6, 10, 62⟩,
  ⟨976, 400, 6, 10, 72⟩,
  ⟨976, 448, 6, 10, 72⟩,
  ⟨976, 464, 6, 10, 70⟩,
  ⟨976, 512, 8, 8, 40⟩,
  ⟨976, 528, 6, 8, 64⟩,
  ⟨976, 576, 6, 8, 64⟩,
  ⟨976, 592, 6, 8, 72⟩,
  ⟨976, 640, 6, 10, 62⟩,
  ⟨976, 656, 6, 10, 72⟩,
  ⟨976, 704, 6, 10, 72⟩,
  ⟨976, 720, 6, 10, 70⟩,
  ⟨976, 768, 6, 10, 62⟩,
  ⟨976, 784, 6, 10, 72⟩,
  ⟨976, 832, 6, 10, 72⟩,
  ⟨976, 848, 6, 10, 70⟩,
  ⟨976, 896, 4, 10, 64⟩,
  ⟨976, 912, 2, 10, 66⟩,
  ⟨976, 960, 2, 10, 66⟩,
  ⟨976, 976, 0, 12, 60⟩,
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
  ⟨977, 384, 4, 8, 68⟩,
  ⟨977, 385, 4, 8, 80⟩,
  ⟨977, 400, 4, 8, 80⟩,
  ⟨977, 401, 4, 8, 86⟩,
  ⟨977, 448, 4, 8, 80⟩,
  ⟨977, 464, 4, 8, 88⟩,
  ⟨977, 512, 6, 6, 42⟩,
  ⟨977, 513, 6, 8, 68⟩,
  ⟨977, 528, 6, 6, 66⟩,
  ⟨977, 529, 6, 8, 82⟩,
  ⟨977, 576, 6, 6, 68⟩,
  ⟨977, 592, 6, 8, 82⟩,
  ⟨977, 640, 4, 8, 68⟩,
  ⟨977, 641, 4, 8, 80⟩,
  ⟨977, 656, 4, 8, 80⟩,
  ⟨977, 657, 4, 8, 86⟩,
  ⟨977, 704, 4, 8, 80⟩,
  ⟨977, 720, 4, 8, 88⟩,
  ⟨977, 768, 4, 8, 68⟩,
  ⟨977, 769, 4, 8, 80⟩,
  ⟨977, 784, 4, 8, 80⟩,
  ⟨977, 785, 4, 8, 86⟩,
  ⟨977, 832, 4, 8, 80⟩,
  ⟨977, 848, 4, 8, 88⟩,
  ⟨977, 896, 4, 10, 74⟩,
  ⟨977, 897, 3, 10, 78⟩,
  ⟨977, 912, 4, 10, 80⟩,
  ⟨977, 913, 2, 10, 78⟩,
  ⟨977, 960, 3, 10, 79⟩,
  ⟨977, 976, 2, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange976Keys : erdos1011PriceS10A6L7EdgeRange976Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange976Domain 976 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange976Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange976Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange976 {R J : Nat}
    (hR : 976 ≤ R ∧ R < 978) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange976Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange976Keys erdos1011PriceS10A6L7EdgeRange976Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange976
