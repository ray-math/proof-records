import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange993Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange993Table : List Erdos1011PriceWitness := [
  ⟨993, 1, 6, 4, 34⟩,
  ⟨993, 32, 6, 6, 36⟩,
  ⟨993, 33, 6, 6, 60⟩,
  ⟨993, 64, 6, 6, 36⟩,
  ⟨993, 65, 6, 6, 60⟩,
  ⟨993, 96, 6, 8, 64⟩,
  ⟨993, 97, 4, 8, 78⟩,
  ⟨993, 128, 6, 6, 36⟩,
  ⟨993, 129, 6, 6, 60⟩,
  ⟨993, 160, 6, 8, 64⟩,
  ⟨993, 161, 4, 8, 78⟩,
  ⟨993, 192, 6, 8, 64⟩,
  ⟨993, 193, 4, 8, 78⟩,
  ⟨993, 224, 4, 8, 78⟩,
  ⟨993, 225, 4, 10, 84⟩,
  ⟨993, 256, 6, 6, 36⟩,
  ⟨993, 257, 6, 6, 60⟩,
  ⟨993, 288, 6, 8, 64⟩,
  ⟨993, 289, 4, 8, 78⟩,
  ⟨993, 320, 6, 8, 64⟩,
  ⟨993, 321, 4, 8, 78⟩,
  ⟨993, 352, 4, 8, 78⟩,
  ⟨993, 353, 4, 10, 84⟩,
  ⟨993, 384, 6, 8, 64⟩,
  ⟨993, 385, 4, 8, 78⟩,
  ⟨993, 416, 4, 8, 78⟩,
  ⟨993, 417, 4, 10, 84⟩,
  ⟨993, 448, 4, 8, 78⟩,
  ⟨993, 449, 4, 10, 84⟩,
  ⟨993, 480, 4, 10, 84⟩,
  ⟨993, 481, 4, 10, 86⟩,
  ⟨993, 512, 6, 6, 36⟩,
  ⟨993, 513, 6, 6, 60⟩,
  ⟨993, 544, 6, 8, 64⟩,
  ⟨993, 545, 4, 8, 78⟩,
  ⟨993, 576, 6, 8, 64⟩,
  ⟨993, 577, 4, 8, 78⟩,
  ⟨993, 608, 4, 8, 78⟩,
  ⟨993, 609, 4, 10, 84⟩,
  ⟨993, 640, 6, 8, 64⟩,
  ⟨993, 641, 4, 8, 78⟩,
  ⟨993, 672, 4, 8, 78⟩,
  ⟨993, 673, 4, 10, 84⟩,
  ⟨993, 704, 4, 8, 78⟩,
  ⟨993, 705, 4, 10, 84⟩,
  ⟨993, 736, 4, 10, 84⟩,
  ⟨993, 737, 4, 10, 86⟩,
  ⟨993, 768, 6, 8, 64⟩,
  ⟨993, 769, 4, 8, 78⟩,
  ⟨993, 800, 4, 8, 78⟩,
  ⟨993, 801, 4, 10, 84⟩,
  ⟨993, 832, 4, 8, 78⟩,
  ⟨993, 833, 4, 10, 84⟩,
  ⟨993, 864, 4, 10, 84⟩,
  ⟨993, 865, 4, 10, 86⟩,
  ⟨993, 896, 4, 8, 78⟩,
  ⟨993, 897, 4, 10, 84⟩,
  ⟨993, 928, 4, 10, 84⟩,
  ⟨993, 929, 4, 10, 86⟩,
  ⟨993, 960, 4, 10, 84⟩,
  ⟨993, 961, 4, 10, 86⟩,
  ⟨993, 992, 0, 12, 80⟩,
  ⟨993, 993, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange993Keys : erdos1011PriceS10A7L5EdgeRange993Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange993Domain 993 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange993Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange993Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange993 {R J : Nat}
    (hR : 993 ≤ R ∧ R < 994) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange993Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange993Keys erdos1011PriceS10A7L5EdgeRange993Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange993
