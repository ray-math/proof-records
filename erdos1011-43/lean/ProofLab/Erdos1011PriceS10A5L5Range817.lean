import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range817Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range817Table : List Erdos1011PriceWitness := [
  ⟨817, 1, 8, 8, 46⟩,
  ⟨817, 16, 8, 8, 46⟩,
  ⟨817, 32, 8, 8, 46⟩,
  ⟨817, 33, 8, 10, 72⟩,
  ⟨817, 48, 8, 10, 72⟩,
  ⟨817, 256, 8, 8, 46⟩,
  ⟨817, 257, 8, 10, 72⟩,
  ⟨817, 272, 8, 10, 72⟩,
  ⟨817, 288, 8, 10, 70⟩,
  ⟨817, 289, 8, 10, 80⟩,
  ⟨817, 304, 8, 10, 80⟩,
  ⟨817, 512, 8, 8, 46⟩,
  ⟨817, 513, 8, 10, 72⟩,
  ⟨817, 528, 8, 10, 72⟩,
  ⟨817, 544, 8, 10, 70⟩,
  ⟨817, 545, 8, 10, 80⟩,
  ⟨817, 560, 8, 10, 80⟩,
  ⟨817, 768, 8, 10, 70⟩,
  ⟨817, 769, 8, 10, 80⟩,
  ⟨817, 784, 8, 10, 80⟩,
  ⟨817, 800, 6, 10, 74⟩,
  ⟨817, 801, 6, 10, 68⟩,
  ⟨817, 816, 6, 10, 68⟩,
  ⟨818, 2, 10, 6, 48⟩,
  ⟨818, 16, 10, 6, 48⟩,
  ⟨818, 18, 8, 8, 76⟩,
  ⟨818, 32, 8, 10, 50⟩,
  ⟨818, 34, 8, 10, 76⟩,
  ⟨818, 48, 8, 10, 76⟩,
  ⟨818, 50, 8, 10, 86⟩,
  ⟨818, 256, 8, 10, 50⟩,
  ⟨818, 258, 8, 10, 76⟩,
  ⟨818, 272, 8, 10, 76⟩,
  ⟨818, 274, 8, 10, 86⟩,
  ⟨818, 288, 8, 10, 72⟩,
  ⟨818, 290, 8, 10, 82⟩,
  ⟨818, 304, 8, 10, 82⟩,
  ⟨818, 306, 8, 10, 76⟩,
  ⟨818, 512, 8, 10, 50⟩,
  ⟨818, 514, 8, 10, 76⟩,
  ⟨818, 528, 8, 10, 76⟩,
  ⟨818, 530, 8, 10, 86⟩,
  ⟨818, 544, 8, 10, 72⟩,
  ⟨818, 546, 8, 10, 82⟩,
  ⟨818, 560, 8, 10, 82⟩,
  ⟨818, 562, 8, 10, 76⟩,
  ⟨818, 768, 8, 10, 72⟩,
  ⟨818, 770, 8, 10, 82⟩,
  ⟨818, 784, 8, 10, 82⟩,
  ⟨818, 786, 8, 10, 76⟩,
  ⟨818, 800, 6, 10, 70⟩,
  ⟨818, 802, 4, 10, 66⟩,
  ⟨818, 816, 4, 10, 66⟩,
  ⟨818, 818, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L5Range817Keys : erdos1011PriceS10A5L5Range817Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range817Domain 817 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range817Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range817Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range817 {R J : Nat}
    (hR : 817 ≤ R ∧ R < 819) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range817Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range817Keys erdos1011PriceS10A5L5Range817Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range817
