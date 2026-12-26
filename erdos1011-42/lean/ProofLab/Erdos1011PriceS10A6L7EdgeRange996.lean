import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange996Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange996Table : List Erdos1011PriceWitness := [
  ⟨996, 4, 6, 4, 36⟩,
  ⟨996, 32, 6, 6, 36⟩,
  ⟨996, 36, 6, 6, 60⟩,
  ⟨996, 64, 6, 6, 36⟩,
  ⟨996, 68, 6, 6, 60⟩,
  ⟨996, 128, 6, 6, 36⟩,
  ⟨996, 132, 6, 6, 62⟩,
  ⟨996, 160, 6, 6, 64⟩,
  ⟨996, 164, 6, 8, 78⟩,
  ⟨996, 192, 6, 6, 64⟩,
  ⟨996, 196, 6, 8, 78⟩,
  ⟨996, 256, 6, 6, 36⟩,
  ⟨996, 260, 6, 6, 62⟩,
  ⟨996, 288, 6, 6, 64⟩,
  ⟨996, 292, 6, 8, 78⟩,
  ⟨996, 320, 6, 6, 64⟩,
  ⟨996, 324, 6, 8, 78⟩,
  ⟨996, 384, 6, 8, 64⟩,
  ⟨996, 388, 4, 8, 78⟩,
  ⟨996, 416, 4, 8, 78⟩,
  ⟨996, 420, 4, 8, 84⟩,
  ⟨996, 448, 4, 8, 78⟩,
  ⟨996, 452, 4, 8, 84⟩,
  ⟨996, 512, 6, 6, 36⟩,
  ⟨996, 516, 6, 6, 62⟩,
  ⟨996, 544, 6, 6, 64⟩,
  ⟨996, 548, 6, 8, 78⟩,
  ⟨996, 576, 6, 6, 64⟩,
  ⟨996, 580, 6, 8, 78⟩,
  ⟨996, 640, 6, 8, 64⟩,
  ⟨996, 644, 4, 8, 78⟩,
  ⟨996, 672, 4, 8, 78⟩,
  ⟨996, 676, 4, 8, 84⟩,
  ⟨996, 704, 4, 8, 78⟩,
  ⟨996, 708, 4, 8, 84⟩,
  ⟨996, 768, 6, 8, 64⟩,
  ⟨996, 772, 4, 8, 78⟩,
  ⟨996, 800, 4, 8, 78⟩,
  ⟨996, 804, 4, 8, 84⟩,
  ⟨996, 832, 4, 8, 78⟩,
  ⟨996, 836, 4, 8, 84⟩,
  ⟨996, 896, 4, 10, 76⟩,
  ⟨996, 900, 4, 10, 82⟩,
  ⟨996, 928, 3, 10, 82⟩,
  ⟨996, 932, 2, 10, 82⟩,
  ⟨996, 960, 3, 10, 82⟩,
  ⟨996, 964, 2, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange996Keys : erdos1011PriceS10A6L7EdgeRange996Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange996Domain 996 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange996Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange996Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange996 {R J : Nat}
    (hR : 996 ≤ R ∧ R < 997) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange996Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange996Keys erdos1011PriceS10A6L7EdgeRange996Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange996
