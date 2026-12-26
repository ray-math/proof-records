import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange963Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange963Table : List Erdos1011PriceWitness := [
  ⟨963, 1, 6, 6, 44⟩,
  ⟨963, 2, 6, 6, 44⟩,
  ⟨963, 64, 6, 6, 44⟩,
  ⟨963, 65, 6, 8, 70⟩,
  ⟨963, 66, 6, 8, 70⟩,
  ⟨963, 128, 6, 6, 44⟩,
  ⟨963, 129, 6, 8, 70⟩,
  ⟨963, 130, 6, 8, 70⟩,
  ⟨963, 192, 6, 8, 70⟩,
  ⟨963, 193, 6, 8, 88⟩,
  ⟨963, 194, 6, 8, 88⟩,
  ⟨963, 256, 6, 6, 44⟩,
  ⟨963, 257, 6, 8, 70⟩,
  ⟨963, 258, 6, 8, 70⟩,
  ⟨963, 320, 6, 8, 70⟩,
  ⟨963, 321, 6, 8, 88⟩,
  ⟨963, 322, 6, 8, 88⟩,
  ⟨963, 384, 6, 8, 70⟩,
  ⟨963, 385, 6, 8, 88⟩,
  ⟨963, 386, 6, 8, 88⟩,
  ⟨963, 448, 4, 10, 88⟩,
  ⟨963, 449, 4, 10, 94⟩,
  ⟨963, 450, 4, 10, 94⟩,
  ⟨963, 512, 6, 6, 44⟩,
  ⟨963, 513, 6, 8, 70⟩,
  ⟨963, 514, 6, 8, 70⟩,
  ⟨963, 576, 6, 8, 70⟩,
  ⟨963, 577, 6, 8, 88⟩,
  ⟨963, 578, 6, 8, 88⟩,
  ⟨963, 640, 6, 8, 70⟩,
  ⟨963, 641, 6, 8, 88⟩,
  ⟨963, 642, 6, 8, 88⟩,
  ⟨963, 704, 4, 10, 88⟩,
  ⟨963, 705, 4, 10, 94⟩,
  ⟨963, 706, 4, 10, 94⟩,
  ⟨963, 768, 6, 8, 70⟩,
  ⟨963, 769, 6, 8, 88⟩,
  ⟨963, 770, 6, 8, 88⟩,
  ⟨963, 832, 4, 10, 88⟩,
  ⟨963, 833, 4, 10, 94⟩,
  ⟨963, 834, 4, 10, 94⟩,
  ⟨963, 896, 4, 10, 88⟩,
  ⟨963, 897, 4, 10, 94⟩,
  ⟨963, 898, 4, 10, 94⟩,
  ⟨963, 960, 4, 12, 88⟩,
  ⟨963, 961, 2, 12, 84⟩,
  ⟨963, 962, 2, 12, 84⟩,
  ⟨964, 4, 8, 6, 38⟩,
  ⟨964, 64, 8, 8, 40⟩,
  ⟨964, 68, 8, 8, 64⟩,
  ⟨964, 128, 8, 8, 40⟩,
  ⟨964, 132, 8, 8, 64⟩,
  ⟨964, 192, 6, 10, 68⟩,
  ⟨964, 196, 6, 10, 78⟩,
  ⟨964, 256, 8, 8, 40⟩,
  ⟨964, 260, 8, 8, 64⟩,
  ⟨964, 320, 6, 10, 68⟩,
  ⟨964, 324, 6, 10, 78⟩,
  ⟨964, 384, 6, 10, 68⟩,
  ⟨964, 388, 6, 10, 78⟩,
  ⟨964, 448, 6, 10, 78⟩,
  ⟨964, 452, 6, 12, 78⟩,
  ⟨964, 512, 8, 8, 40⟩,
  ⟨964, 516, 8, 8, 64⟩,
  ⟨964, 576, 6, 10, 68⟩,
  ⟨964, 580, 6, 10, 78⟩,
  ⟨964, 640, 6, 10, 68⟩,
  ⟨964, 644, 6, 10, 78⟩,
  ⟨964, 704, 6, 10, 78⟩,
  ⟨964, 708, 6, 12, 78⟩,
  ⟨964, 768, 6, 10, 68⟩,
  ⟨964, 772, 6, 10, 78⟩,
  ⟨964, 832, 6, 10, 78⟩,
  ⟨964, 836, 6, 12, 78⟩,
  ⟨964, 896, 6, 10, 78⟩,
  ⟨964, 900, 6, 12, 78⟩,
  ⟨964, 960, 4, 12, 68⟩,
  ⟨964, 964, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange963Keys : erdos1011PriceS10A6L5StarRange963Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange963Domain 963 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange963Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange963Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange963 {R J : Nat}
    (hR : 963 ≤ R ∧ R < 965) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange963Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange963Keys erdos1011PriceS10A6L5StarRange963Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange963
