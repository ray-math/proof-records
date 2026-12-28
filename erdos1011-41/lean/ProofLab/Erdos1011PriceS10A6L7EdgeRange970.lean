import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange970Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange970Table : List Erdos1011PriceWitness := [
  ⟨970, 2, 8, 4, 44⟩,
  ⟨970, 8, 8, 4, 46⟩,
  ⟨970, 10, 6, 4, 72⟩,
  ⟨970, 64, 8, 4, 46⟩,
  ⟨970, 66, 6, 4, 72⟩,
  ⟨970, 72, 6, 4, 72⟩,
  ⟨970, 74, 6, 6, 84⟩,
  ⟨970, 128, 6, 8, 46⟩,
  ⟨970, 130, 6, 6, 72⟩,
  ⟨970, 136, 6, 8, 72⟩,
  ⟨970, 138, 6, 8, 86⟩,
  ⟨970, 192, 6, 8, 72⟩,
  ⟨970, 194, 6, 8, 86⟩,
  ⟨970, 200, 6, 8, 86⟩,
  ⟨970, 202, 6, 8, 88⟩,
  ⟨970, 256, 6, 8, 46⟩,
  ⟨970, 258, 6, 6, 72⟩,
  ⟨970, 264, 6, 8, 72⟩,
  ⟨970, 266, 6, 8, 86⟩,
  ⟨970, 320, 6, 8, 72⟩,
  ⟨970, 322, 6, 8, 86⟩,
  ⟨970, 328, 6, 8, 86⟩,
  ⟨970, 330, 6, 8, 88⟩,
  ⟨970, 384, 6, 8, 72⟩,
  ⟨970, 386, 4, 8, 86⟩,
  ⟨970, 392, 4, 8, 86⟩,
  ⟨970, 394, 4, 8, 92⟩,
  ⟨970, 448, 4, 8, 86⟩,
  ⟨970, 450, 4, 8, 92⟩,
  ⟨970, 456, 4, 8, 90⟩,
  ⟨970, 458, 6, 10, 84⟩,
  ⟨970, 512, 6, 8, 46⟩,
  ⟨970, 514, 6, 6, 72⟩,
  ⟨970, 520, 6, 8, 72⟩,
  ⟨970, 522, 6, 8, 86⟩,
  ⟨970, 576, 6, 8, 72⟩,
  ⟨970, 578, 6, 8, 86⟩,
  ⟨970, 584, 6, 8, 86⟩,
  ⟨970, 586, 6, 8, 88⟩,
  ⟨970, 640, 6, 8, 72⟩,
  ⟨970, 642, 4, 8, 86⟩,
  ⟨970, 648, 4, 8, 86⟩,
  ⟨970, 650, 4, 8, 92⟩,
  ⟨970, 704, 4, 8, 86⟩,
  ⟨970, 706, 4, 8, 92⟩,
  ⟨970, 712, 4, 8, 90⟩,
  ⟨970, 714, 6, 10, 84⟩,
  ⟨970, 768, 6, 8, 72⟩,
  ⟨970, 770, 4, 8, 86⟩,
  ⟨970, 776, 4, 8, 86⟩,
  ⟨970, 778, 4, 8, 92⟩,
  ⟨970, 832, 4, 8, 86⟩,
  ⟨970, 834, 4, 8, 92⟩,
  ⟨970, 840, 4, 8, 90⟩,
  ⟨970, 842, 6, 10, 84⟩,
  ⟨970, 896, 3, 10, 73⟩,
  ⟨970, 898, 2, 10, 76⟩,
  ⟨970, 904, 2, 10, 76⟩,
  ⟨970, 906, 0, 12, 76⟩,
  ⟨970, 960, 2, 10, 76⟩,
  ⟨970, 962, 0, 12, 76⟩,
  ⟨970, 968, 0, 12, 70⟩,
  ⟨970, 970, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L7EdgeRange970Keys : erdos1011PriceS10A6L7EdgeRange970Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange970Domain 970 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange970Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange970Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange970 {R J : Nat}
    (hR : 970 ≤ R ∧ R < 971) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange970Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange970Keys erdos1011PriceS10A6L7EdgeRange970Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange970
