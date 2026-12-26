import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange966Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange966Table : List Erdos1011PriceWitness := [
  ⟨966, 2, 6, 6, 44⟩,
  ⟨966, 4, 6, 6, 44⟩,
  ⟨966, 64, 6, 6, 44⟩,
  ⟨966, 66, 6, 8, 70⟩,
  ⟨966, 68, 6, 8, 70⟩,
  ⟨966, 128, 6, 6, 44⟩,
  ⟨966, 130, 6, 8, 70⟩,
  ⟨966, 132, 6, 8, 70⟩,
  ⟨966, 192, 6, 8, 70⟩,
  ⟨966, 194, 6, 8, 88⟩,
  ⟨966, 196, 6, 8, 88⟩,
  ⟨966, 256, 6, 6, 44⟩,
  ⟨966, 258, 6, 8, 70⟩,
  ⟨966, 260, 6, 8, 70⟩,
  ⟨966, 320, 6, 8, 70⟩,
  ⟨966, 322, 6, 8, 88⟩,
  ⟨966, 324, 6, 8, 88⟩,
  ⟨966, 384, 6, 8, 70⟩,
  ⟨966, 386, 6, 8, 88⟩,
  ⟨966, 388, 6, 8, 88⟩,
  ⟨966, 448, 4, 10, 88⟩,
  ⟨966, 450, 4, 10, 94⟩,
  ⟨966, 452, 4, 10, 94⟩,
  ⟨966, 512, 6, 6, 44⟩,
  ⟨966, 514, 6, 8, 70⟩,
  ⟨966, 516, 6, 8, 70⟩,
  ⟨966, 576, 6, 8, 70⟩,
  ⟨966, 578, 6, 8, 88⟩,
  ⟨966, 580, 6, 8, 88⟩,
  ⟨966, 640, 6, 8, 70⟩,
  ⟨966, 642, 6, 8, 88⟩,
  ⟨966, 644, 6, 8, 88⟩,
  ⟨966, 704, 4, 10, 88⟩,
  ⟨966, 706, 4, 10, 94⟩,
  ⟨966, 708, 4, 10, 94⟩,
  ⟨966, 768, 6, 8, 70⟩,
  ⟨966, 770, 6, 8, 88⟩,
  ⟨966, 772, 6, 8, 88⟩,
  ⟨966, 832, 4, 10, 88⟩,
  ⟨966, 834, 4, 10, 94⟩,
  ⟨966, 836, 4, 10, 94⟩,
  ⟨966, 896, 4, 10, 88⟩,
  ⟨966, 898, 4, 10, 94⟩,
  ⟨966, 900, 4, 10, 94⟩,
  ⟨966, 960, 4, 12, 90⟩,
  ⟨966, 962, 2, 12, 90⟩,
  ⟨966, 964, 2, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange966Keys : erdos1011PriceS10A7L5EdgeRange966Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange966Domain 966 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange966Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange966Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange966 {R J : Nat}
    (hR : 966 ≤ R ∧ R < 967) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange966Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange966Keys erdos1011PriceS10A7L5EdgeRange966Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange966
