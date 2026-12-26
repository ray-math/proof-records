import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange968Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange968Table : List Erdos1011PriceWitness := [
  ⟨968, 8, 8, 6, 38⟩,
  ⟨968, 64, 8, 6, 38⟩,
  ⟨968, 72, 6, 6, 60⟩,
  ⟨968, 128, 6, 8, 40⟩,
  ⟨968, 136, 6, 8, 60⟩,
  ⟨968, 192, 6, 8, 60⟩,
  ⟨968, 200, 6, 8, 68⟩,
  ⟨968, 256, 6, 8, 40⟩,
  ⟨968, 264, 6, 8, 60⟩,
  ⟨968, 320, 6, 8, 60⟩,
  ⟨968, 328, 6, 8, 68⟩,
  ⟨968, 384, 6, 8, 60⟩,
  ⟨968, 392, 6, 10, 70⟩,
  ⟨968, 448, 6, 10, 70⟩,
  ⟨968, 456, 6, 10, 68⟩,
  ⟨968, 512, 6, 8, 40⟩,
  ⟨968, 520, 6, 8, 60⟩,
  ⟨968, 576, 6, 8, 60⟩,
  ⟨968, 584, 6, 8, 68⟩,
  ⟨968, 640, 6, 8, 60⟩,
  ⟨968, 648, 6, 10, 70⟩,
  ⟨968, 704, 6, 10, 70⟩,
  ⟨968, 712, 6, 10, 68⟩,
  ⟨968, 768, 6, 8, 60⟩,
  ⟨968, 776, 6, 10, 70⟩,
  ⟨968, 832, 6, 10, 70⟩,
  ⟨968, 840, 6, 10, 68⟩,
  ⟨968, 896, 4, 10, 66⟩,
  ⟨968, 904, 4, 10, 68⟩,
  ⟨968, 960, 4, 10, 68⟩,
  ⟨968, 968, 0, 12, 60⟩,
  ⟨969, 1, 6, 6, 36⟩,
  ⟨969, 8, 6, 4, 36⟩,
  ⟨969, 9, 6, 6, 60⟩,
  ⟨969, 64, 6, 6, 36⟩,
  ⟨969, 72, 6, 6, 60⟩,
  ⟨969, 128, 6, 6, 36⟩,
  ⟨969, 129, 6, 6, 64⟩,
  ⟨969, 136, 6, 6, 62⟩,
  ⟨969, 137, 6, 8, 78⟩,
  ⟨969, 192, 6, 6, 64⟩,
  ⟨969, 200, 6, 8, 78⟩,
  ⟨969, 256, 6, 6, 36⟩,
  ⟨969, 257, 6, 6, 64⟩,
  ⟨969, 264, 6, 6, 62⟩,
  ⟨969, 265, 6, 8, 78⟩,
  ⟨969, 320, 6, 6, 64⟩,
  ⟨969, 328, 6, 8, 78⟩,
  ⟨969, 384, 6, 8, 64⟩,
  ⟨969, 385, 4, 8, 78⟩,
  ⟨969, 392, 4, 8, 78⟩,
  ⟨969, 393, 4, 8, 84⟩,
  ⟨969, 448, 4, 8, 78⟩,
  ⟨969, 456, 4, 8, 84⟩,
  ⟨969, 512, 6, 6, 36⟩,
  ⟨969, 513, 6, 6, 64⟩,
  ⟨969, 520, 6, 6, 62⟩,
  ⟨969, 521, 6, 8, 78⟩,
  ⟨969, 576, 6, 6, 64⟩,
  ⟨969, 584, 6, 8, 78⟩,
  ⟨969, 640, 6, 8, 64⟩,
  ⟨969, 641, 4, 8, 78⟩,
  ⟨969, 648, 4, 8, 78⟩,
  ⟨969, 649, 4, 8, 84⟩,
  ⟨969, 704, 4, 8, 78⟩,
  ⟨969, 712, 4, 8, 84⟩,
  ⟨969, 768, 6, 8, 64⟩,
  ⟨969, 769, 4, 8, 78⟩,
  ⟨969, 776, 4, 8, 78⟩,
  ⟨969, 777, 4, 8, 84⟩,
  ⟨969, 832, 4, 8, 78⟩,
  ⟨969, 840, 4, 8, 84⟩,
  ⟨969, 896, 4, 10, 76⟩,
  ⟨969, 897, 3, 10, 82⟩,
  ⟨969, 904, 4, 10, 82⟩,
  ⟨969, 905, 2, 10, 82⟩,
  ⟨969, 960, 3, 10, 82⟩,
  ⟨969, 968, 2, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange968Keys : erdos1011PriceS10A6L7EdgeRange968Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange968Domain 968 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange968Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange968Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange968 {R J : Nat}
    (hR : 968 ≤ R ∧ R < 970) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange968Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange968Keys erdos1011PriceS10A6L7EdgeRange968Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange968
