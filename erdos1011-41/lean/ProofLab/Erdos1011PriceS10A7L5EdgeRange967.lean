import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange967Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange967Table : List Erdos1011PriceWitness := [
  ⟨967, 1, 6, 4, 42⟩,
  ⟨967, 2, 6, 6, 42⟩,
  ⟨967, 4, 6, 4, 42⟩,
  ⟨967, 5, 4, 6, 72⟩,
  ⟨967, 64, 6, 6, 42⟩,
  ⟨967, 65, 4, 6, 72⟩,
  ⟨967, 66, 4, 6, 72⟩,
  ⟨967, 68, 4, 6, 72⟩,
  ⟨967, 69, 4, 6, 88⟩,
  ⟨967, 128, 6, 6, 42⟩,
  ⟨967, 129, 4, 6, 72⟩,
  ⟨967, 130, 4, 6, 72⟩,
  ⟨967, 132, 4, 6, 72⟩,
  ⟨967, 133, 4, 6, 88⟩,
  ⟨967, 192, 4, 6, 72⟩,
  ⟨967, 193, 4, 8, 88⟩,
  ⟨967, 194, 4, 8, 88⟩,
  ⟨967, 196, 4, 8, 88⟩,
  ⟨967, 197, 4, 8, 98⟩,
  ⟨967, 256, 6, 6, 42⟩,
  ⟨967, 257, 4, 6, 72⟩,
  ⟨967, 258, 4, 6, 72⟩,
  ⟨967, 260, 4, 6, 72⟩,
  ⟨967, 261, 4, 6, 88⟩,
  ⟨967, 320, 4, 6, 72⟩,
  ⟨967, 321, 4, 8, 88⟩,
  ⟨967, 322, 4, 8, 88⟩,
  ⟨967, 324, 4, 8, 88⟩,
  ⟨967, 325, 4, 8, 98⟩,
  ⟨967, 384, 4, 6, 72⟩,
  ⟨967, 385, 4, 8, 88⟩,
  ⟨967, 386, 4, 8, 88⟩,
  ⟨967, 388, 4, 8, 88⟩,
  ⟨967, 389, 4, 8, 98⟩,
  ⟨967, 448, 4, 8, 88⟩,
  ⟨967, 449, 4, 10, 100⟩,
  ⟨967, 450, 4, 10, 100⟩,
  ⟨967, 452, 4, 10, 100⟩,
  ⟨967, 453, 4, 10, 104⟩,
  ⟨967, 512, 6, 6, 42⟩,
  ⟨967, 513, 4, 6, 72⟩,
  ⟨967, 514, 4, 6, 72⟩,
  ⟨967, 516, 4, 6, 72⟩,
  ⟨967, 517, 4, 6, 88⟩,
  ⟨967, 576, 4, 6, 72⟩,
  ⟨967, 577, 4, 8, 88⟩,
  ⟨967, 578, 4, 8, 88⟩,
  ⟨967, 580, 4, 8, 88⟩,
  ⟨967, 581, 4, 8, 98⟩,
  ⟨967, 640, 4, 6, 72⟩,
  ⟨967, 641, 4, 8, 88⟩,
  ⟨967, 642, 4, 8, 88⟩,
  ⟨967, 644, 4, 8, 88⟩,
  ⟨967, 645, 4, 8, 98⟩,
  ⟨967, 704, 4, 8, 88⟩,
  ⟨967, 705, 4, 10, 100⟩,
  ⟨967, 706, 4, 10, 100⟩,
  ⟨967, 708, 4, 10, 100⟩,
  ⟨967, 709, 4, 10, 104⟩,
  ⟨967, 768, 4, 6, 72⟩,
  ⟨967, 769, 4, 8, 88⟩,
  ⟨967, 770, 4, 8, 88⟩,
  ⟨967, 772, 4, 8, 88⟩,
  ⟨967, 773, 4, 8, 98⟩,
  ⟨967, 832, 4, 8, 88⟩,
  ⟨967, 833, 4, 10, 100⟩,
  ⟨967, 834, 4, 10, 100⟩,
  ⟨967, 836, 4, 10, 100⟩,
  ⟨967, 837, 4, 10, 104⟩,
  ⟨967, 896, 4, 8, 88⟩,
  ⟨967, 897, 4, 10, 100⟩,
  ⟨967, 898, 4, 10, 100⟩,
  ⟨967, 900, 4, 10, 100⟩,
  ⟨967, 901, 4, 10, 104⟩,
  ⟨967, 960, 4, 10, 100⟩,
  ⟨967, 961, 2, 12, 104⟩,
  ⟨967, 962, 2, 12, 102⟩,
  ⟨967, 964, 2, 12, 104⟩,
  ⟨967, 965, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange967Keys : erdos1011PriceS10A7L5EdgeRange967Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange967Domain 967 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange967Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange967Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange967 {R J : Nat}
    (hR : 967 ≤ R ∧ R < 968) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange967Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange967Keys erdos1011PriceS10A7L5EdgeRange967Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange967
