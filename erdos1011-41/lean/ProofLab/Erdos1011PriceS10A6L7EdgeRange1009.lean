import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1009Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1009Table : List Erdos1011PriceWitness := [
  ⟨1009, 1, 4, 4, 38⟩,
  ⟨1009, 16, 4, 4, 38⟩,
  ⟨1009, 17, 4, 4, 60⟩,
  ⟨1009, 32, 4, 4, 38⟩,
  ⟨1009, 33, 4, 6, 60⟩,
  ⟨1009, 64, 4, 4, 38⟩,
  ⟨1009, 80, 4, 6, 60⟩,
  ⟨1009, 128, 4, 4, 38⟩,
  ⟨1009, 129, 4, 6, 60⟩,
  ⟨1009, 144, 4, 6, 60⟩,
  ⟨1009, 145, 4, 6, 76⟩,
  ⟨1009, 160, 4, 6, 60⟩,
  ⟨1009, 161, 4, 6, 78⟩,
  ⟨1009, 192, 4, 6, 60⟩,
  ⟨1009, 208, 4, 6, 78⟩,
  ⟨1009, 256, 4, 4, 38⟩,
  ⟨1009, 257, 4, 6, 60⟩,
  ⟨1009, 272, 4, 6, 60⟩,
  ⟨1009, 273, 4, 6, 76⟩,
  ⟨1009, 288, 4, 6, 60⟩,
  ⟨1009, 289, 4, 6, 78⟩,
  ⟨1009, 320, 4, 6, 60⟩,
  ⟨1009, 336, 4, 6, 78⟩,
  ⟨1009, 384, 4, 6, 60⟩,
  ⟨1009, 385, 4, 6, 78⟩,
  ⟨1009, 400, 4, 6, 78⟩,
  ⟨1009, 401, 4, 8, 88⟩,
  ⟨1009, 416, 4, 8, 78⟩,
  ⟨1009, 417, 4, 8, 90⟩,
  ⟨1009, 448, 4, 8, 78⟩,
  ⟨1009, 464, 4, 8, 90⟩,
  ⟨1009, 512, 4, 4, 38⟩,
  ⟨1009, 513, 4, 6, 60⟩,
  ⟨1009, 528, 4, 6, 60⟩,
  ⟨1009, 529, 4, 6, 76⟩,
  ⟨1009, 544, 4, 6, 60⟩,
  ⟨1009, 545, 4, 6, 78⟩,
  ⟨1009, 576, 4, 6, 60⟩,
  ⟨1009, 592, 4, 6, 78⟩,
  ⟨1009, 640, 4, 6, 60⟩,
  ⟨1009, 641, 4, 6, 78⟩,
  ⟨1009, 656, 4, 6, 78⟩,
  ⟨1009, 657, 4, 8, 88⟩,
  ⟨1009, 672, 4, 8, 78⟩,
  ⟨1009, 673, 4, 8, 90⟩,
  ⟨1009, 704, 4, 8, 78⟩,
  ⟨1009, 720, 4, 8, 90⟩,
  ⟨1009, 768, 4, 6, 60⟩,
  ⟨1009, 769, 4, 6, 78⟩,
  ⟨1009, 784, 4, 6, 78⟩,
  ⟨1009, 785, 4, 8, 88⟩,
  ⟨1009, 800, 4, 8, 78⟩,
  ⟨1009, 801, 4, 8, 90⟩,
  ⟨1009, 832, 4, 8, 78⟩,
  ⟨1009, 848, 4, 8, 90⟩,
  ⟨1009, 896, 4, 8, 78⟩,
  ⟨1009, 897, 3, 9, 89⟩,
  ⟨1009, 912, 3, 9, 89⟩,
  ⟨1009, 913, 2, 10, 92⟩,
  ⟨1009, 928, 3, 10, 88⟩,
  ⟨1009, 929, 2, 10, 94⟩,
  ⟨1009, 960, 3, 10, 88⟩,
  ⟨1009, 976, 2, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange1009Keys : erdos1011PriceS10A6L7EdgeRange1009Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1009Domain 1009 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1009Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1009Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1009 {R J : Nat}
    (hR : 1009 ≤ R ∧ R < 1010) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1009Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1009Keys erdos1011PriceS10A6L7EdgeRange1009Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1009
