import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange984Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange984Table : List Erdos1011PriceWitness := [
  ⟨984, 8, 6, 6, 42⟩,
  ⟨984, 16, 6, 4, 42⟩,
  ⟨984, 64, 6, 4, 40⟩,
  ⟨984, 72, 6, 6, 66⟩,
  ⟨984, 80, 6, 6, 66⟩,
  ⟨984, 128, 6, 6, 42⟩,
  ⟨984, 136, 6, 8, 68⟩,
  ⟨984, 144, 6, 6, 68⟩,
  ⟨984, 192, 6, 6, 66⟩,
  ⟨984, 200, 6, 8, 82⟩,
  ⟨984, 208, 6, 8, 82⟩,
  ⟨984, 256, 6, 6, 42⟩,
  ⟨984, 264, 6, 8, 68⟩,
  ⟨984, 272, 6, 6, 68⟩,
  ⟨984, 320, 6, 6, 66⟩,
  ⟨984, 328, 6, 8, 82⟩,
  ⟨984, 336, 6, 8, 82⟩,
  ⟨984, 384, 4, 8, 68⟩,
  ⟨984, 392, 4, 8, 80⟩,
  ⟨984, 400, 4, 8, 80⟩,
  ⟨984, 448, 4, 8, 80⟩,
  ⟨984, 456, 4, 8, 86⟩,
  ⟨984, 464, 4, 8, 88⟩,
  ⟨984, 512, 6, 6, 42⟩,
  ⟨984, 520, 6, 8, 68⟩,
  ⟨984, 528, 6, 6, 68⟩,
  ⟨984, 576, 6, 6, 66⟩,
  ⟨984, 584, 6, 8, 82⟩,
  ⟨984, 592, 6, 8, 82⟩,
  ⟨984, 640, 4, 8, 68⟩,
  ⟨984, 648, 4, 8, 80⟩,
  ⟨984, 656, 4, 8, 80⟩,
  ⟨984, 704, 4, 8, 80⟩,
  ⟨984, 712, 4, 8, 86⟩,
  ⟨984, 720, 4, 8, 88⟩,
  ⟨984, 768, 4, 8, 68⟩,
  ⟨984, 776, 4, 8, 80⟩,
  ⟨984, 784, 4, 8, 80⟩,
  ⟨984, 832, 4, 8, 80⟩,
  ⟨984, 840, 4, 8, 86⟩,
  ⟨984, 848, 4, 8, 88⟩,
  ⟨984, 896, 4, 10, 74⟩,
  ⟨984, 904, 3, 10, 78⟩,
  ⟨984, 912, 3, 10, 79⟩,
  ⟨984, 960, 4, 10, 80⟩,
  ⟨984, 968, 2, 10, 78⟩,
  ⟨984, 976, 2, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange984Keys : erdos1011PriceS10A6L7EdgeRange984Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange984Domain 984 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange984Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange984Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange984 {R J : Nat}
    (hR : 984 ≤ R ∧ R < 985) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange984Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange984Keys erdos1011PriceS10A6L7EdgeRange984Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange984
