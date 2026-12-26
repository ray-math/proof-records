import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange976Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange976Table : List Erdos1011PriceWitness := [
  ⟨976, 16, 8, 6, 38⟩,
  ⟨976, 64, 8, 8, 40⟩,
  ⟨976, 80, 8, 8, 64⟩,
  ⟨976, 128, 8, 8, 40⟩,
  ⟨976, 144, 8, 8, 64⟩,
  ⟨976, 192, 6, 10, 68⟩,
  ⟨976, 208, 6, 10, 78⟩,
  ⟨976, 256, 8, 8, 40⟩,
  ⟨976, 272, 8, 8, 64⟩,
  ⟨976, 320, 6, 10, 68⟩,
  ⟨976, 336, 6, 10, 78⟩,
  ⟨976, 384, 6, 10, 68⟩,
  ⟨976, 400, 6, 10, 78⟩,
  ⟨976, 448, 6, 10, 78⟩,
  ⟨976, 464, 6, 12, 78⟩,
  ⟨976, 512, 8, 8, 40⟩,
  ⟨976, 528, 8, 8, 64⟩,
  ⟨976, 576, 6, 10, 68⟩,
  ⟨976, 592, 6, 10, 78⟩,
  ⟨976, 640, 6, 10, 68⟩,
  ⟨976, 656, 6, 10, 78⟩,
  ⟨976, 704, 6, 10, 78⟩,
  ⟨976, 720, 6, 12, 78⟩,
  ⟨976, 768, 6, 10, 68⟩,
  ⟨976, 784, 6, 10, 78⟩,
  ⟨976, 832, 6, 10, 78⟩,
  ⟨976, 848, 6, 12, 78⟩,
  ⟨976, 896, 6, 10, 78⟩,
  ⟨976, 912, 6, 12, 78⟩,
  ⟨976, 960, 4, 12, 74⟩,
  ⟨976, 976, 0, 12, 70⟩,
  ⟨977, 1, 6, 6, 44⟩,
  ⟨977, 16, 6, 6, 44⟩,
  ⟨977, 64, 6, 6, 44⟩,
  ⟨977, 65, 6, 8, 70⟩,
  ⟨977, 80, 6, 8, 70⟩,
  ⟨977, 128, 6, 6, 44⟩,
  ⟨977, 129, 6, 8, 70⟩,
  ⟨977, 144, 6, 8, 70⟩,
  ⟨977, 192, 6, 8, 70⟩,
  ⟨977, 193, 6, 8, 88⟩,
  ⟨977, 208, 6, 8, 88⟩,
  ⟨977, 256, 6, 6, 44⟩,
  ⟨977, 257, 6, 8, 70⟩,
  ⟨977, 272, 6, 8, 70⟩,
  ⟨977, 320, 6, 8, 70⟩,
  ⟨977, 321, 6, 8, 88⟩,
  ⟨977, 336, 6, 8, 88⟩,
  ⟨977, 384, 6, 8, 70⟩,
  ⟨977, 385, 6, 8, 88⟩,
  ⟨977, 400, 6, 8, 88⟩,
  ⟨977, 448, 4, 10, 88⟩,
  ⟨977, 449, 4, 10, 94⟩,
  ⟨977, 464, 4, 10, 94⟩,
  ⟨977, 512, 6, 6, 44⟩,
  ⟨977, 513, 6, 8, 70⟩,
  ⟨977, 528, 6, 8, 70⟩,
  ⟨977, 576, 6, 8, 70⟩,
  ⟨977, 577, 6, 8, 88⟩,
  ⟨977, 592, 6, 8, 88⟩,
  ⟨977, 640, 6, 8, 70⟩,
  ⟨977, 641, 6, 8, 88⟩,
  ⟨977, 656, 6, 8, 88⟩,
  ⟨977, 704, 4, 10, 88⟩,
  ⟨977, 705, 4, 10, 94⟩,
  ⟨977, 720, 4, 10, 94⟩,
  ⟨977, 768, 6, 8, 70⟩,
  ⟨977, 769, 6, 8, 88⟩,
  ⟨977, 784, 6, 8, 88⟩,
  ⟨977, 832, 4, 10, 88⟩,
  ⟨977, 833, 4, 10, 94⟩,
  ⟨977, 848, 4, 10, 94⟩,
  ⟨977, 896, 4, 10, 88⟩,
  ⟨977, 897, 4, 10, 94⟩,
  ⟨977, 912, 4, 10, 94⟩,
  ⟨977, 960, 4, 12, 90⟩,
  ⟨977, 961, 2, 12, 90⟩,
  ⟨977, 976, 2, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange976Keys : erdos1011PriceS10A7L5EdgeRange976Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange976Domain 976 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange976Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange976Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange976 {R J : Nat}
    (hR : 976 ≤ R ∧ R < 978) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange976Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange976Keys erdos1011PriceS10A7L5EdgeRange976Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange976
