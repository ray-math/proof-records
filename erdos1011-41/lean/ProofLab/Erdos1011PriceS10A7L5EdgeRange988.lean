import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange988Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange988Table : List Erdos1011PriceWitness := [
  ⟨988, 4, 6, 4, 42⟩,
  ⟨988, 8, 6, 6, 42⟩,
  ⟨988, 16, 6, 4, 42⟩,
  ⟨988, 20, 4, 6, 72⟩,
  ⟨988, 64, 6, 6, 42⟩,
  ⟨988, 68, 4, 6, 72⟩,
  ⟨988, 72, 4, 6, 72⟩,
  ⟨988, 80, 4, 6, 72⟩,
  ⟨988, 84, 4, 6, 88⟩,
  ⟨988, 128, 6, 6, 42⟩,
  ⟨988, 132, 4, 6, 72⟩,
  ⟨988, 136, 4, 6, 72⟩,
  ⟨988, 144, 4, 6, 72⟩,
  ⟨988, 148, 4, 6, 88⟩,
  ⟨988, 192, 4, 6, 72⟩,
  ⟨988, 196, 4, 8, 88⟩,
  ⟨988, 200, 4, 8, 88⟩,
  ⟨988, 208, 4, 8, 88⟩,
  ⟨988, 212, 4, 8, 98⟩,
  ⟨988, 256, 6, 6, 42⟩,
  ⟨988, 260, 4, 6, 72⟩,
  ⟨988, 264, 4, 6, 72⟩,
  ⟨988, 272, 4, 6, 72⟩,
  ⟨988, 276, 4, 6, 88⟩,
  ⟨988, 320, 4, 6, 72⟩,
  ⟨988, 324, 4, 8, 88⟩,
  ⟨988, 328, 4, 8, 88⟩,
  ⟨988, 336, 4, 8, 88⟩,
  ⟨988, 340, 4, 8, 98⟩,
  ⟨988, 384, 4, 6, 72⟩,
  ⟨988, 388, 4, 8, 88⟩,
  ⟨988, 392, 4, 8, 88⟩,
  ⟨988, 400, 4, 8, 88⟩,
  ⟨988, 404, 4, 8, 98⟩,
  ⟨988, 448, 4, 8, 88⟩,
  ⟨988, 452, 4, 10, 100⟩,
  ⟨988, 456, 4, 10, 100⟩,
  ⟨988, 464, 4, 10, 100⟩,
  ⟨988, 468, 4, 10, 104⟩,
  ⟨988, 512, 6, 6, 42⟩,
  ⟨988, 516, 4, 6, 72⟩,
  ⟨988, 520, 4, 6, 72⟩,
  ⟨988, 528, 4, 6, 72⟩,
  ⟨988, 532, 4, 6, 88⟩,
  ⟨988, 576, 4, 6, 72⟩,
  ⟨988, 580, 4, 8, 88⟩,
  ⟨988, 584, 4, 8, 88⟩,
  ⟨988, 592, 4, 8, 88⟩,
  ⟨988, 596, 4, 8, 98⟩,
  ⟨988, 640, 4, 6, 72⟩,
  ⟨988, 644, 4, 8, 88⟩,
  ⟨988, 648, 4, 8, 88⟩,
  ⟨988, 656, 4, 8, 88⟩,
  ⟨988, 660, 4, 8, 98⟩,
  ⟨988, 704, 4, 8, 88⟩,
  ⟨988, 708, 4, 10, 100⟩,
  ⟨988, 712, 4, 10, 100⟩,
  ⟨988, 720, 4, 10, 100⟩,
  ⟨988, 724, 4, 10, 104⟩,
  ⟨988, 768, 4, 6, 72⟩,
  ⟨988, 772, 4, 8, 88⟩,
  ⟨988, 776, 4, 8, 88⟩,
  ⟨988, 784, 4, 8, 88⟩,
  ⟨988, 788, 4, 8, 98⟩,
  ⟨988, 832, 4, 8, 88⟩,
  ⟨988, 836, 4, 10, 100⟩,
  ⟨988, 840, 4, 10, 100⟩,
  ⟨988, 848, 4, 10, 100⟩,
  ⟨988, 852, 4, 10, 104⟩,
  ⟨988, 896, 4, 8, 88⟩,
  ⟨988, 900, 4, 10, 100⟩,
  ⟨988, 904, 4, 10, 100⟩,
  ⟨988, 912, 4, 10, 100⟩,
  ⟨988, 916, 4, 10, 104⟩,
  ⟨988, 960, 4, 10, 100⟩,
  ⟨988, 964, 2, 12, 104⟩,
  ⟨988, 968, 2, 12, 102⟩,
  ⟨988, 976, 2, 12, 104⟩,
  ⟨988, 980, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange988Keys : erdos1011PriceS10A7L5EdgeRange988Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange988Domain 988 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange988Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange988Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange988 {R J : Nat}
    (hR : 988 ≤ R ∧ R < 989) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange988Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange988Keys erdos1011PriceS10A7L5EdgeRange988Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange988
