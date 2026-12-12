"""電光板の実装。左上が bit 0、右下が bit 24。"""


def press(board, key):
    row, col = divmod(key, 5)
    for dr, dc in [(0, 0), (0, 1), (0, -1), (1, 0), (-1, 0)]:
        y, x = row + dr, col + dc
        if 0 <= y < 5 and 0 <= x < 5:
            board ^= 1 << (5*y + x)
    return board


def initial():
    return 0
