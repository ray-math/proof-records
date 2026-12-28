import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange980Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange980Table : List Erdos1011PriceWitness := [
  ⟨980, 4, 8, 4, 46⟩,
  ⟨980, 16, 8, 4, 44⟩,
  ⟨980, 20, 6, 4, 72⟩,
  ⟨980, 64, 8, 4, 46⟩,
  ⟨980, 68, 6, 4, 72⟩,
  ⟨980, 80, 6, 4, 72⟩,
  ⟨980, 84, 6, 6, 84⟩,
  ⟨980, 128, 6, 8, 46⟩,
  ⟨980, 132, 6, 8, 72⟩,
  ⟨980, 144, 6, 6, 72⟩,
  ⟨980, 148, 6, 8, 86⟩,
  ⟨980, 192, 6, 8, 72⟩,
  ⟨980, 196, 6, 8, 86⟩,
  ⟨980, 208, 6, 8, 86⟩,
  ⟨980, 212, 6, 8, 88⟩,
  ⟨980, 256, 6, 8, 46⟩,
  ⟨980, 260, 6, 8, 72⟩,
  ⟨980, 272, 6, 6, 72⟩,
  ⟨980, 276, 6, 8, 86⟩,
  ⟨980, 320, 6, 8, 72⟩,
  ⟨980, 324, 6, 8, 86⟩,
  ⟨980, 336, 6, 8, 86⟩,
  ⟨980, 340, 6, 8, 88⟩,
  ⟨980, 384, 6, 8, 72⟩,
  ⟨980, 388, 4, 8, 86⟩,
  ⟨980, 400, 4, 8, 86⟩,
  ⟨980, 404, 4, 8, 92⟩,
  ⟨980, 448, 4, 8, 86⟩,
  ⟨980, 452, 4, 8, 90⟩,
  ⟨980, 464, 4, 8, 92⟩,
  ⟨980, 468, 6, 10, 84⟩,
  ⟨980, 512, 6, 8, 46⟩,
  ⟨980, 516, 6, 8, 72⟩,
  ⟨980, 528, 6, 6, 72⟩,
  ⟨980, 532, 6, 8, 86⟩,
  ⟨980, 576, 6, 8, 72⟩,
  ⟨980, 580, 6, 8, 86⟩,
  ⟨980, 592, 6, 8, 86⟩,
  ⟨980, 596, 6, 8, 88⟩,
  ⟨980, 640, 6, 8, 72⟩,
  ⟨980, 644, 4, 8, 86⟩,
  ⟨980, 656, 4, 8, 86⟩,
  ⟨980, 660, 4, 8, 92⟩,
  ⟨980, 704, 4, 8, 86⟩,
  ⟨980, 708, 4, 8, 90⟩,
  ⟨980, 720, 4, 8, 92⟩,
  ⟨980, 724, 6, 10, 84⟩,
  ⟨980, 768, 6, 8, 72⟩,
  ⟨980, 772, 4, 8, 86⟩,
  ⟨980, 784, 4, 8, 86⟩,
  ⟨980, 788, 4, 8, 92⟩,
  ⟨980, 832, 4, 8, 86⟩,
  ⟨980, 836, 4, 8, 90⟩,
  ⟨980, 848, 4, 8, 92⟩,
  ⟨980, 852, 6, 10, 84⟩,
  ⟨980, 896, 3, 10, 73⟩,
  ⟨980, 900, 2, 10, 76⟩,
  ⟨980, 912, 2, 10, 76⟩,
  ⟨980, 916, 0, 12, 76⟩,
  ⟨980, 960, 2, 10, 76⟩,
  ⟨980, 964, 0, 12, 70⟩,
  ⟨980, 976, 0, 12, 76⟩,
  ⟨980, 980, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L7EdgeRange980Keys : erdos1011PriceS10A6L7EdgeRange980Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange980Domain 980 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange980Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange980Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange980 {R J : Nat}
    (hR : 980 ≤ R ∧ R < 981) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange980Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange980Keys erdos1011PriceS10A6L7EdgeRange980Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange980
