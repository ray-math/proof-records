import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange920Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange920Table : List Erdos1011PriceWitness := [
  ⟨920, 8, 6, 6, 36⟩,
  ⟨920, 16, 6, 6, 36⟩,
  ⟨920, 128, 6, 6, 36⟩,
  ⟨920, 136, 6, 8, 56⟩,
  ⟨920, 144, 6, 8, 56⟩,
  ⟨920, 256, 6, 6, 36⟩,
  ⟨920, 264, 6, 8, 56⟩,
  ⟨920, 272, 6, 8, 56⟩,
  ⟨920, 384, 6, 8, 56⟩,
  ⟨920, 392, 6, 10, 68⟩,
  ⟨920, 400, 6, 10, 68⟩,
  ⟨920, 512, 6, 6, 36⟩,
  ⟨920, 520, 6, 8, 56⟩,
  ⟨920, 528, 6, 8, 56⟩,
  ⟨920, 640, 6, 8, 56⟩,
  ⟨920, 648, 6, 10, 68⟩,
  ⟨920, 656, 6, 10, 68⟩,
  ⟨920, 768, 6, 8, 56⟩,
  ⟨920, 776, 6, 10, 68⟩,
  ⟨920, 784, 6, 10, 68⟩,
  ⟨920, 896, 4, 10, 68⟩,
  ⟨920, 904, 4, 10, 70⟩,
  ⟨920, 912, 4, 10, 70⟩,
  ⟨921, 1, 6, 4, 36⟩,
  ⟨921, 8, 6, 6, 36⟩,
  ⟨921, 9, 6, 6, 60⟩,
  ⟨921, 16, 6, 6, 36⟩,
  ⟨921, 17, 6, 6, 60⟩,
  ⟨921, 128, 6, 6, 36⟩,
  ⟨921, 129, 6, 6, 62⟩,
  ⟨921, 136, 6, 6, 64⟩,
  ⟨921, 137, 6, 8, 78⟩,
  ⟨921, 144, 6, 6, 64⟩,
  ⟨921, 145, 6, 8, 78⟩,
  ⟨921, 256, 6, 6, 36⟩,
  ⟨921, 257, 6, 6, 62⟩,
  ⟨921, 264, 6, 6, 64⟩,
  ⟨921, 265, 6, 8, 78⟩,
  ⟨921, 272, 6, 6, 64⟩,
  ⟨921, 273, 6, 8, 78⟩,
  ⟨921, 384, 6, 8, 64⟩,
  ⟨921, 385, 4, 8, 78⟩,
  ⟨921, 392, 4, 8, 78⟩,
  ⟨921, 393, 4, 8, 84⟩,
  ⟨921, 400, 4, 8, 78⟩,
  ⟨921, 401, 4, 8, 84⟩,
  ⟨921, 512, 6, 6, 36⟩,
  ⟨921, 513, 6, 6, 62⟩,
  ⟨921, 520, 6, 6, 64⟩,
  ⟨921, 521, 6, 8, 78⟩,
  ⟨921, 528, 6, 6, 64⟩,
  ⟨921, 529, 6, 8, 78⟩,
  ⟨921, 640, 6, 8, 64⟩,
  ⟨921, 641, 4, 8, 78⟩,
  ⟨921, 648, 4, 8, 78⟩,
  ⟨921, 649, 4, 8, 84⟩,
  ⟨921, 656, 4, 8, 78⟩,
  ⟨921, 657, 4, 8, 84⟩,
  ⟨921, 768, 6, 8, 64⟩,
  ⟨921, 769, 4, 8, 78⟩,
  ⟨921, 776, 4, 8, 78⟩,
  ⟨921, 777, 4, 8, 84⟩,
  ⟨921, 784, 4, 8, 78⟩,
  ⟨921, 785, 4, 8, 84⟩,
  ⟨921, 896, 4, 10, 76⟩,
  ⟨921, 897, 4, 10, 82⟩,
  ⟨921, 904, 3, 10, 82⟩,
  ⟨921, 905, 2, 10, 82⟩,
  ⟨921, 912, 3, 10, 82⟩,
  ⟨921, 913, 2, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange920Keys : erdos1011PriceS10A6L7EdgeRange920Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange920Domain 920 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange920Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange920Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange920 {R J : Nat}
    (hR : 920 ≤ R ∧ R < 922) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange920Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange920Keys erdos1011PriceS10A6L7EdgeRange920Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange920
