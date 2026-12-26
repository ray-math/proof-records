import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange910Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange910Table : List Erdos1011PriceWitness := [
  ⟨910, 2, 6, 4, 36⟩,
  ⟨910, 4, 6, 6, 36⟩,
  ⟨910, 8, 6, 4, 36⟩,
  ⟨910, 10, 6, 6, 60⟩,
  ⟨910, 128, 6, 6, 36⟩,
  ⟨910, 130, 6, 6, 62⟩,
  ⟨910, 132, 4, 8, 64⟩,
  ⟨910, 136, 6, 6, 62⟩,
  ⟨910, 138, 4, 8, 78⟩,
  ⟨910, 256, 6, 6, 36⟩,
  ⟨910, 258, 6, 6, 62⟩,
  ⟨910, 260, 4, 8, 64⟩,
  ⟨910, 264, 6, 6, 62⟩,
  ⟨910, 266, 4, 8, 78⟩,
  ⟨910, 384, 4, 8, 64⟩,
  ⟨910, 386, 4, 8, 76⟩,
  ⟨910, 388, 4, 8, 76⟩,
  ⟨910, 392, 4, 8, 76⟩,
  ⟨910, 394, 4, 8, 84⟩,
  ⟨910, 512, 6, 6, 36⟩,
  ⟨910, 514, 6, 6, 62⟩,
  ⟨910, 516, 4, 8, 64⟩,
  ⟨910, 520, 6, 6, 62⟩,
  ⟨910, 522, 4, 8, 78⟩,
  ⟨910, 640, 4, 8, 64⟩,
  ⟨910, 642, 4, 8, 76⟩,
  ⟨910, 644, 4, 8, 76⟩,
  ⟨910, 648, 4, 8, 76⟩,
  ⟨910, 650, 4, 8, 84⟩,
  ⟨910, 768, 4, 8, 64⟩,
  ⟨910, 770, 4, 8, 76⟩,
  ⟨910, 772, 4, 8, 76⟩,
  ⟨910, 776, 4, 8, 76⟩,
  ⟨910, 778, 4, 8, 84⟩,
  ⟨910, 896, 4, 8, 76⟩,
  ⟨910, 898, 4, 10, 82⟩,
  ⟨910, 900, 3, 10, 82⟩,
  ⟨910, 904, 4, 10, 82⟩,
  ⟨910, 906, 4, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange910Keys : erdos1011PriceS10A6L7EdgeRange910Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange910Domain 910 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange910Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange910Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange910 {R J : Nat}
    (hR : 910 ≤ R ∧ R < 911) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange910Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange910Keys erdos1011PriceS10A6L7EdgeRange910Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange910
