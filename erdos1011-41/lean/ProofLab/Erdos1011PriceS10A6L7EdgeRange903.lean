import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange903Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange903Table : List Erdos1011PriceWitness := [
  ⟨903, 1, 6, 4, 36⟩,
  ⟨903, 2, 6, 6, 36⟩,
  ⟨903, 4, 6, 4, 36⟩,
  ⟨903, 5, 6, 6, 60⟩,
  ⟨903, 128, 6, 6, 36⟩,
  ⟨903, 129, 6, 6, 62⟩,
  ⟨903, 130, 4, 8, 64⟩,
  ⟨903, 132, 6, 6, 62⟩,
  ⟨903, 133, 4, 8, 78⟩,
  ⟨903, 256, 6, 6, 36⟩,
  ⟨903, 257, 6, 6, 62⟩,
  ⟨903, 258, 4, 8, 64⟩,
  ⟨903, 260, 6, 6, 62⟩,
  ⟨903, 261, 4, 8, 78⟩,
  ⟨903, 384, 4, 8, 64⟩,
  ⟨903, 385, 4, 8, 76⟩,
  ⟨903, 386, 4, 8, 76⟩,
  ⟨903, 388, 4, 8, 76⟩,
  ⟨903, 389, 4, 8, 84⟩,
  ⟨903, 512, 6, 6, 36⟩,
  ⟨903, 513, 6, 6, 62⟩,
  ⟨903, 514, 4, 8, 64⟩,
  ⟨903, 516, 6, 6, 62⟩,
  ⟨903, 517, 4, 8, 78⟩,
  ⟨903, 640, 4, 8, 64⟩,
  ⟨903, 641, 4, 8, 76⟩,
  ⟨903, 642, 4, 8, 76⟩,
  ⟨903, 644, 4, 8, 76⟩,
  ⟨903, 645, 4, 8, 84⟩,
  ⟨903, 768, 4, 8, 64⟩,
  ⟨903, 769, 4, 8, 76⟩,
  ⟨903, 770, 4, 8, 76⟩,
  ⟨903, 772, 4, 8, 76⟩,
  ⟨903, 773, 4, 8, 84⟩,
  ⟨903, 896, 4, 8, 76⟩,
  ⟨903, 897, 4, 10, 82⟩,
  ⟨903, 898, 3, 10, 82⟩,
  ⟨903, 900, 4, 10, 82⟩,
  ⟨903, 901, 4, 10, 84⟩,
  ⟨904, 8, 8, 6, 30⟩,
  ⟨904, 128, 8, 8, 32⟩,
  ⟨904, 136, 8, 8, 48⟩,
  ⟨904, 256, 8, 8, 32⟩,
  ⟨904, 264, 8, 8, 48⟩,
  ⟨904, 384, 6, 10, 52⟩,
  ⟨904, 392, 8, 10, 54⟩,
  ⟨904, 512, 8, 8, 32⟩,
  ⟨904, 520, 8, 8, 48⟩,
  ⟨904, 640, 6, 10, 52⟩,
  ⟨904, 648, 8, 10, 54⟩,
  ⟨904, 768, 6, 10, 52⟩,
  ⟨904, 776, 8, 10, 54⟩,
  ⟨904, 896, 4, 12, 54⟩,
  ⟨904, 904, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange903Keys : erdos1011PriceS10A6L7EdgeRange903Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange903Domain 903 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange903Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange903Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange903 {R J : Nat}
    (hR : 903 ≤ R ∧ R < 905) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange903Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange903Keys erdos1011PriceS10A6L7EdgeRange903Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange903
