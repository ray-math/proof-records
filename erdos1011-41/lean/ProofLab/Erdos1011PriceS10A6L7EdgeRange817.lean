import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange817Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange817Table : List Erdos1011PriceWitness := [
  ⟨817, 1, 8, 6, 42⟩,
  ⟨817, 16, 8, 8, 44⟩,
  ⟨817, 17, 8, 8, 68⟩,
  ⟨817, 32, 8, 6, 44⟩,
  ⟨817, 33, 8, 8, 68⟩,
  ⟨817, 256, 8, 8, 44⟩,
  ⟨817, 257, 8, 8, 68⟩,
  ⟨817, 272, 8, 10, 70⟩,
  ⟨817, 273, 8, 10, 80⟩,
  ⟨817, 288, 8, 8, 70⟩,
  ⟨817, 289, 8, 10, 80⟩,
  ⟨817, 512, 8, 8, 44⟩,
  ⟨817, 513, 8, 8, 68⟩,
  ⟨817, 528, 8, 10, 70⟩,
  ⟨817, 529, 8, 10, 80⟩,
  ⟨817, 544, 8, 8, 70⟩,
  ⟨817, 545, 8, 10, 80⟩,
  ⟨817, 768, 6, 10, 64⟩,
  ⟨817, 769, 6, 10, 74⟩,
  ⟨817, 784, 6, 10, 74⟩,
  ⟨817, 785, 6, 10, 74⟩,
  ⟨817, 800, 6, 10, 74⟩,
  ⟨817, 801, 6, 10, 76⟩,
  ⟨818, 2, 8, 6, 40⟩,
  ⟨818, 16, 8, 8, 40⟩,
  ⟨818, 18, 8, 8, 64⟩,
  ⟨818, 32, 8, 8, 40⟩,
  ⟨818, 34, 8, 8, 64⟩,
  ⟨818, 256, 8, 8, 40⟩,
  ⟨818, 258, 8, 8, 66⟩,
  ⟨818, 272, 8, 8, 68⟩,
  ⟨818, 274, 6, 10, 78⟩,
  ⟨818, 288, 8, 8, 68⟩,
  ⟨818, 290, 6, 10, 78⟩,
  ⟨818, 512, 8, 8, 40⟩,
  ⟨818, 514, 8, 8, 66⟩,
  ⟨818, 528, 8, 8, 68⟩,
  ⟨818, 530, 6, 10, 78⟩,
  ⟨818, 544, 8, 8, 68⟩,
  ⟨818, 546, 6, 10, 78⟩,
  ⟨818, 768, 6, 10, 66⟩,
  ⟨818, 770, 6, 10, 76⟩,
  ⟨818, 784, 6, 10, 76⟩,
  ⟨818, 786, 6, 10, 76⟩,
  ⟨818, 800, 6, 10, 76⟩,
  ⟨818, 802, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange817Keys : erdos1011PriceS10A6L7EdgeRange817Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange817Domain 817 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange817Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange817Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange817 {R J : Nat}
    (hR : 817 ≤ R ∧ R < 819) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange817Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange817Keys erdos1011PriceS10A6L7EdgeRange817Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange817
