import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange819Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange819Table : List Erdos1011PriceWitness := [
  ⟨819, 1, 8, 6, 46⟩,
  ⟨819, 2, 6, 6, 48⟩,
  ⟨819, 16, 6, 6, 48⟩,
  ⟨819, 17, 6, 6, 74⟩,
  ⟨819, 18, 6, 8, 72⟩,
  ⟨819, 32, 8, 6, 46⟩,
  ⟨819, 33, 6, 6, 76⟩,
  ⟨819, 34, 6, 6, 74⟩,
  ⟨819, 256, 6, 8, 46⟩,
  ⟨819, 257, 6, 8, 72⟩,
  ⟨819, 258, 6, 8, 72⟩,
  ⟨819, 272, 6, 8, 72⟩,
  ⟨819, 273, 6, 8, 88⟩,
  ⟨819, 274, 6, 8, 88⟩,
  ⟨819, 288, 6, 8, 72⟩,
  ⟨819, 289, 6, 8, 90⟩,
  ⟨819, 290, 6, 8, 88⟩,
  ⟨819, 512, 6, 8, 46⟩,
  ⟨819, 513, 6, 8, 72⟩,
  ⟨819, 514, 6, 8, 72⟩,
  ⟨819, 528, 6, 8, 72⟩,
  ⟨819, 529, 6, 8, 88⟩,
  ⟨819, 530, 6, 8, 88⟩,
  ⟨819, 544, 6, 8, 72⟩,
  ⟨819, 545, 6, 8, 90⟩,
  ⟨819, 546, 6, 8, 88⟩,
  ⟨819, 768, 6, 8, 72⟩,
  ⟨819, 769, 6, 10, 88⟩,
  ⟨819, 770, 4, 10, 86⟩,
  ⟨819, 784, 4, 10, 86⟩,
  ⟨819, 785, 4, 10, 90⟩,
  ⟨819, 786, 4, 10, 86⟩,
  ⟨819, 800, 6, 10, 88⟩,
  ⟨819, 801, 4, 10, 96⟩,
  ⟨819, 802, 4, 10, 90⟩,
  ⟨820, 4, 8, 6, 42⟩,
  ⟨820, 16, 8, 6, 44⟩,
  ⟨820, 20, 8, 8, 68⟩,
  ⟨820, 32, 8, 8, 44⟩,
  ⟨820, 36, 8, 8, 68⟩,
  ⟨820, 256, 8, 8, 44⟩,
  ⟨820, 260, 8, 8, 68⟩,
  ⟨820, 272, 8, 8, 70⟩,
  ⟨820, 276, 8, 10, 80⟩,
  ⟨820, 288, 8, 10, 70⟩,
  ⟨820, 292, 8, 10, 80⟩,
  ⟨820, 512, 8, 8, 44⟩,
  ⟨820, 516, 8, 8, 68⟩,
  ⟨820, 528, 8, 8, 70⟩,
  ⟨820, 532, 8, 10, 80⟩,
  ⟨820, 544, 8, 10, 70⟩,
  ⟨820, 548, 8, 10, 80⟩,
  ⟨820, 768, 6, 10, 64⟩,
  ⟨820, 772, 6, 10, 74⟩,
  ⟨820, 784, 6, 10, 74⟩,
  ⟨820, 788, 6, 10, 76⟩,
  ⟨820, 800, 6, 10, 74⟩,
  ⟨820, 804, 6, 10, 74⟩]

theorem erdos1011PriceS10A6L7EdgeRange819Keys : erdos1011PriceS10A6L7EdgeRange819Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange819Domain 819 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange819Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange819Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange819 {R J : Nat}
    (hR : 819 ≤ R ∧ R < 821) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange819Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange819Keys erdos1011PriceS10A6L7EdgeRange819Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange819
