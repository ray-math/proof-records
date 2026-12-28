import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange996Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange996Table : List Erdos1011PriceWitness := [
  ⟨996, 4, 6, 4, 34⟩,
  ⟨996, 32, 6, 6, 36⟩,
  ⟨996, 36, 6, 6, 60⟩,
  ⟨996, 64, 6, 6, 36⟩,
  ⟨996, 68, 6, 6, 60⟩,
  ⟨996, 96, 6, 8, 64⟩,
  ⟨996, 100, 4, 8, 78⟩,
  ⟨996, 128, 6, 6, 36⟩,
  ⟨996, 132, 6, 6, 60⟩,
  ⟨996, 160, 6, 8, 64⟩,
  ⟨996, 164, 4, 8, 78⟩,
  ⟨996, 192, 6, 8, 64⟩,
  ⟨996, 196, 4, 8, 78⟩,
  ⟨996, 224, 4, 8, 78⟩,
  ⟨996, 228, 4, 10, 84⟩,
  ⟨996, 256, 6, 6, 36⟩,
  ⟨996, 260, 6, 6, 60⟩,
  ⟨996, 288, 6, 8, 64⟩,
  ⟨996, 292, 4, 8, 78⟩,
  ⟨996, 320, 6, 8, 64⟩,
  ⟨996, 324, 4, 8, 78⟩,
  ⟨996, 352, 4, 8, 78⟩,
  ⟨996, 356, 4, 10, 84⟩,
  ⟨996, 384, 6, 8, 64⟩,
  ⟨996, 388, 4, 8, 78⟩,
  ⟨996, 416, 4, 8, 78⟩,
  ⟨996, 420, 4, 10, 84⟩,
  ⟨996, 448, 4, 8, 78⟩,
  ⟨996, 452, 4, 10, 84⟩,
  ⟨996, 480, 4, 10, 84⟩,
  ⟨996, 484, 4, 10, 86⟩,
  ⟨996, 512, 6, 6, 36⟩,
  ⟨996, 516, 6, 6, 60⟩,
  ⟨996, 544, 6, 8, 64⟩,
  ⟨996, 548, 4, 8, 78⟩,
  ⟨996, 576, 6, 8, 64⟩,
  ⟨996, 580, 4, 8, 78⟩,
  ⟨996, 608, 4, 8, 78⟩,
  ⟨996, 612, 4, 10, 84⟩,
  ⟨996, 640, 6, 8, 64⟩,
  ⟨996, 644, 4, 8, 78⟩,
  ⟨996, 672, 4, 8, 78⟩,
  ⟨996, 676, 4, 10, 84⟩,
  ⟨996, 704, 4, 8, 78⟩,
  ⟨996, 708, 4, 10, 84⟩,
  ⟨996, 736, 4, 10, 84⟩,
  ⟨996, 740, 4, 10, 86⟩,
  ⟨996, 768, 6, 8, 64⟩,
  ⟨996, 772, 4, 8, 78⟩,
  ⟨996, 800, 4, 8, 78⟩,
  ⟨996, 804, 4, 10, 84⟩,
  ⟨996, 832, 4, 8, 78⟩,
  ⟨996, 836, 4, 10, 84⟩,
  ⟨996, 864, 4, 10, 84⟩,
  ⟨996, 868, 4, 10, 86⟩,
  ⟨996, 896, 4, 8, 78⟩,
  ⟨996, 900, 4, 10, 84⟩,
  ⟨996, 928, 4, 10, 84⟩,
  ⟨996, 932, 4, 10, 86⟩,
  ⟨996, 960, 4, 10, 84⟩,
  ⟨996, 964, 4, 10, 86⟩,
  ⟨996, 992, 0, 12, 80⟩,
  ⟨996, 996, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange996Keys : erdos1011PriceS10A7L5EdgeRange996Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange996Domain 996 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange996Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange996Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange996 {R J : Nat}
    (hR : 996 ≤ R ∧ R < 997) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange996Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange996Keys erdos1011PriceS10A7L5EdgeRange996Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange996
