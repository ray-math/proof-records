import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange922Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange922Table : List Erdos1011PriceWitness := [
  ⟨922, 2, 6, 4, 40⟩,
  ⟨922, 8, 6, 4, 42⟩,
  ⟨922, 10, 6, 6, 66⟩,
  ⟨922, 16, 6, 6, 42⟩,
  ⟨922, 18, 6, 6, 66⟩,
  ⟨922, 128, 6, 6, 42⟩,
  ⟨922, 130, 6, 6, 66⟩,
  ⟨922, 136, 6, 6, 68⟩,
  ⟨922, 138, 6, 8, 82⟩,
  ⟨922, 144, 6, 8, 68⟩,
  ⟨922, 146, 6, 8, 82⟩,
  ⟨922, 256, 6, 6, 42⟩,
  ⟨922, 258, 6, 6, 66⟩,
  ⟨922, 264, 6, 6, 68⟩,
  ⟨922, 266, 6, 8, 82⟩,
  ⟨922, 272, 6, 8, 68⟩,
  ⟨922, 274, 6, 8, 82⟩,
  ⟨922, 384, 4, 8, 68⟩,
  ⟨922, 386, 4, 8, 80⟩,
  ⟨922, 392, 4, 8, 80⟩,
  ⟨922, 394, 4, 8, 88⟩,
  ⟨922, 400, 4, 8, 80⟩,
  ⟨922, 402, 4, 8, 86⟩,
  ⟨922, 512, 6, 6, 42⟩,
  ⟨922, 514, 6, 6, 66⟩,
  ⟨922, 520, 6, 6, 68⟩,
  ⟨922, 522, 6, 8, 82⟩,
  ⟨922, 528, 6, 8, 68⟩,
  ⟨922, 530, 6, 8, 82⟩,
  ⟨922, 640, 4, 8, 68⟩,
  ⟨922, 642, 4, 8, 80⟩,
  ⟨922, 648, 4, 8, 80⟩,
  ⟨922, 650, 4, 8, 88⟩,
  ⟨922, 656, 4, 8, 80⟩,
  ⟨922, 658, 4, 8, 86⟩,
  ⟨922, 768, 4, 8, 68⟩,
  ⟨922, 770, 4, 8, 80⟩,
  ⟨922, 776, 4, 8, 80⟩,
  ⟨922, 778, 4, 8, 88⟩,
  ⟨922, 784, 4, 8, 80⟩,
  ⟨922, 786, 4, 8, 86⟩,
  ⟨922, 896, 4, 10, 74⟩,
  ⟨922, 898, 4, 10, 80⟩,
  ⟨922, 904, 3, 10, 79⟩,
  ⟨922, 906, 2, 10, 82⟩,
  ⟨922, 912, 3, 10, 78⟩,
  ⟨922, 914, 2, 10, 78⟩]

theorem erdos1011PriceS10A6L7EdgeRange922Keys : erdos1011PriceS10A6L7EdgeRange922Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange922Domain 922 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange922Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange922Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange922 {R J : Nat}
    (hR : 922 ≤ R ∧ R < 923) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange922Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange922Keys erdos1011PriceS10A6L7EdgeRange922Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange922
